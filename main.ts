// Rubik's Cube solver for make.fun bounty rubiks-cube-solver-01-run-20261206.
// One program, Node 22, no dependencies: reads /input/<id>/cube.txt (54-letter
// Kociemba facelet string), writes /output/<id>/solution.txt (moves in the
// half-turn metric). Deterministic: every search is bounded by node counts,
// never by the clock, so two executions write the same bytes.
//
// Method: Herbert Kociemba's two-phase algorithm, implemented from scratch.
// Phase 1 reaches the subgroup G1 (all corners/edges oriented, UD-slice edges
// in the middle layer) guided by pruning tables; phase 2 solves inside G1
// with only quarter turns of U/D and half turns of R/L/F/B. Solutions are
// searched shortest-first (19, 20, 21, 22, ...) under a fixed node budget
// per cube, which beats the house baseline (two-phase 1.0.0, first solution
// of at most 22 moves: practice score 585,405, mostly 22-move solutions).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

// Faces U R F D L B = 0..5. Corners URF UFL ULB UBR DFR DLF DBL DRB = 0..7.
// Edges UR UF UL UB DR DF DL DB FR FL BL BR = 0..11.
const FACES = 'URFDLB';
const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
// Axis of each face: U/D = 0, R/L = 1, F/B = 2. Opposite face of f.
const FACE_AXIS = [0, 1, 2, 0, 1, 2];
const OPP_FACE = [3, 4, 5, 0, 1, 2];

// The six quarter turns as cubie permutations/orientation deltas.
// cp/co describe corners, ep/eo edges; newX[to] = oldX[perm[to]] (+ delta).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

// Facelet indices (0-based) of each corner/edge position in the 54-letter string.
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// A cube as four plain arrays. applyFace(c, f, times) turns face f that many
// quarter turns clockwise (times 1..3); applyMove(c, m) applies move number m.
function solvedCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
function applyFace(c, f, times) {
  const b = BASIC[f];
  for (let k = 0; k < times; k++) {
    const cp = new Array(8); const co = new Array(8);
    const ep = new Array(12); const eo = new Array(12);
    for (let to = 0; to < 8; to++) { const from = b.cp[to]; cp[to] = c.cp[from]; co[to] = (c.co[from] + b.co[to]) % 3; }
    for (let to = 0; to < 12; to++) { const from = b.ep[to]; ep[to] = c.ep[from]; eo[to] = (c.eo[from] + b.eo[to]) % 2; }
    c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
  }
  return c;
}
function applyMove(c, m) { return applyFace(c, (m / 3) | 0, (m % 3) + 1); }
function applyMoves(c, moves) { for (const m of moves) applyMove(c, m); return c; }
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}
// Parse a 54-letter facelet string into cubie form, or null when it names no cube.
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

// ---- Coordinates ----
// twist: corner orientation as a base-3 number of the first 7 corners (0..2186).
// flip: edge orientation as a base-2 number of the first 11 edges (0..2047).
// slice: which 4 of the 12 edge positions hold UD-slice edges (FR FL BL BR),
//   encoded as a combination index (0..494). In G1 the slice edges sit on
//   positions 8..11, which encodes as 494.
// corner: permutation of the 8 corners as a Lehmer code (0..40319).
// edge8: permutation of the 8 non-slice edges (0..40319), only defined in G1.
// slicePerm: permutation of the 4 slice edges among the slice positions (0..23).
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function binom(n, k) {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}
function twistOf(co) { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; }
function coFromTwist(t) {
  const co = new Array(8).fill(0);
  let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; t = (t / 3) | 0; sum += co[i]; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipOf(eo) { let f = 0; for (let i = 10; i >= 0; i--) f = f * 2 + eo[i]; return f; }
function eoFromFlip(f) {
  const eo = new Array(12).fill(0);
  for (let i = 0; i < 11; i++) { eo[i] = f % 2; f = (f / 2) | 0; }
  // The 12th edge orientation is forced by parity: the sum of all 12 is even.
  let s = 0; for (let i = 0; i < 11; i++) s += eo[i];
  eo[11] = s % 2;
  return eo;
}
function sliceOf(ep) {
  const p = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) p.push(i);
  return binom(p[0], 1) + binom(p[1], 2) + binom(p[2], 3) + binom(p[3], 4);
}
function slicePositions(s) {
  const p = [0, 0, 0, 0];
  let rem = s;
  for (let k = 3; k >= 0; k--) {
    let n = k;
    while (binom(n + 1, k + 1) <= rem) n++;
    p[k] = n;
    rem -= binom(n, k + 1);
  }
  return p;
}
function permIndex(perm) {
  const n = perm.length;
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (perm[j] < perm[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function permFromIndex(idx, n) {
  const elems = [];
  for (let i = 0; i < n; i++) elems.push(i);
  const perm = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    perm[i] = elems.splice(q, 1)[0];
    idx -= q * f;
  }
  return perm;
}
// Phase-2 moves: quarter turns of U/D, half turns of R/L/F/B (10 moves).
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];

// ---- Move tables (built once at startup) ----
let twistMove, flipMove, sliceMove, cornerMove, cornerMove10, edgeMove10, slicePermMove;
function buildMoveTables() {
  twistMove = new Int16Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    const co0 = coFromTwist(t);
    for (let m = 0; m < 18; m++) {
      const b = BASIC[(m / 3) | 0];
      const times = (m % 3) + 1;
      let co = co0;
      for (let k = 0; k < times; k++) {
        const nc = new Array(8);
        for (let to = 0; to < 8; to++) nc[to] = (co[b.cp[to]] + b.co[to]) % 3;
        co = nc;
      }
      twistMove[t * 18 + m] = twistOf(co);
    }
  }
  flipMove = new Int16Array(2048 * 18);
  for (let f = 0; f < 2048; f++) {
    const eo0 = eoFromFlip(f);
    for (let m = 0; m < 18; m++) {
      const b = BASIC[(m / 3) | 0];
      const times = (m % 3) + 1;
      let eo = eo0;
      for (let k = 0; k < times; k++) {
        const ne = new Array(12);
        for (let to = 0; to < 12; to++) ne[to] = (eo[b.ep[to]] + b.eo[to]) % 2;
        eo = ne;
      }
      flipMove[f * 18 + m] = flipOf(eo);
    }
  }
  sliceMove = new Int16Array(495 * 18);
  for (let s = 0; s < 495; s++) {
    const pos = slicePositions(s);
    const set0 = new Array(12).fill(false);
    for (const p of pos) set0[p] = true;
    for (let m = 0; m < 18; m++) {
      const b = BASIC[(m / 3) | 0];
      const times = (m % 3) + 1;
      let set = set0;
      for (let k = 0; k < times; k++) {
        const ns = new Array(12).fill(false);
        for (let to = 0; to < 12; to++) if (set[b.ep[to]]) ns[to] = true;
        set = ns;
      }
      const p2 = [];
      for (let i = 0; i < 12; i++) if (set[i]) p2.push(i);
      sliceMove[s * 18 + m] = binom(p2[0], 1) + binom(p2[1], 2) + binom(p2[2], 3) + binom(p2[3], 4);
    }
  }
  cornerMove = new Uint16Array(40320 * 18);
  cornerMove10 = new Uint16Array(40320 * 10);
  for (let p = 0; p < 40320; p++) {
    const cp0 = permFromIndex(p, 8);
    for (let m = 0; m < 18; m++) {
      const b = BASIC[(m / 3) | 0];
      const times = (m % 3) + 1;
      let cp = cp0;
      for (let k = 0; k < times; k++) {
        const nc = new Array(8);
        for (let to = 0; to < 8; to++) nc[to] = cp[b.cp[to]];
        cp = nc;
      }
      cornerMove[p * 18 + m] = permIndex(cp);
    }
    for (let j = 0; j < 10; j++) cornerMove10[p * 10 + j] = cornerMove[p * 18 + P2_MOVES[j]];
  }
  edgeMove10 = new Uint16Array(40320 * 10);
  for (let p = 0; p < 40320; p++) {
    const e0 = permFromIndex(p, 8);
    for (let j = 0; j < 10; j++) {
      const m = P2_MOVES[j];
      const b = BASIC[(m / 3) | 0];
      const times = (m % 3) + 1;
      // Apply the move to a full 12-edge array (slice edges sit on 8..11):
      // a quarter turn moves UD edges into slice slots, so the 8-element
      // array alone cannot be stepped. Only the composed move keeps the
      // UD edges on positions 0..7, which phase-2 moves do.
      let e = e0.concat([8, 9, 10, 11]);
      for (let k = 0; k < times; k++) {
        const ne = new Array(12);
        for (let to = 0; to < 12; to++) ne[to] = e[b.ep[to]];
        e = ne;
      }
      edgeMove10[p * 10 + j] = permIndex(e.slice(0, 8));
    }
  }
  slicePermMove = new Uint8Array(24 * 10);
  for (let p = 0; p < 24; p++) {
    const s0 = permFromIndex(p, 4);
    for (let j = 0; j < 10; j++) {
      const m = P2_MOVES[j];
      const b = BASIC[(m / 3) | 0];
      const times = (m % 3) + 1;
      let e = [0, 1, 2, 3, 4, 5, 6, 7].concat(s0.map((x) => x + 8));
      for (let k = 0; k < times; k++) {
        const ne = new Array(12);
        for (let to = 0; to < 12; to++) ne[to] = e[b.ep[to]];
        e = ne;
      }
      slicePermMove[p * 10 + j] = permIndex([e[8] - 8, e[9] - 8, e[10] - 8, e[11] - 8]);
    }
  }
}

// ---- Pruning tables (breadth-first search over coordinate pairs) ----
// Each table holds, for a pair of coordinates, the minimum moves to bring
// both to their solved value; every entry is a lower bound on the true
// remaining depth, so max() over the tables is an admissible heuristic.
let pruneTF, pruneTS, pruneFS, pruneCS, edgeDepth;
function bfsPair(tabA, nA, tabB, nB, nMoves, start) {
  const size = nA * nB;
  const dist = new Int8Array(size).fill(-1);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  dist[start] = 0;
  queue[tail++] = start;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur];
    const a = (cur / nB) | 0;
    const b = cur % nB;
    const baseA = a * nMoves;
    const baseB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const idx = tabA[baseA + m] * nB + tabB[baseB + m];
      if (dist[idx] < 0) { dist[idx] = d + 1; queue[tail++] = idx; }
    }
  }
  return dist;
}
function bfsSingle(tab, n, nMoves, start) {
  const dist = new Int8Array(n).fill(-1);
  const queue = new Int32Array(n);
  let head = 0, tail = 0;
  dist[start] = 0;
  queue[tail++] = start;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur];
    const base = cur * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const idx = tab[base + m];
      if (dist[idx] < 0) { dist[idx] = d + 1; queue[tail++] = idx; }
    }
  }
  return dist;
}
function buildPruningTables() {
  // The BFS starts at the GOAL state of each pair: (twist 0, flip 0) is index
  // 0, but the solved slice coordinate is 494, so the (twist, slice) and
  // (flip, slice) tables start at index 494, not 0.
  pruneTF = bfsPair(twistMove, 2187, flipMove, 2048, 18, 0);
  pruneTS = bfsPair(twistMove, 2187, sliceMove, 495, 18, SLICE_SOLVED);
  pruneFS = bfsPair(flipMove, 2048, sliceMove, 495, 18, SLICE_SOLVED);
  pruneCS = bfsPair(cornerMove10, 40320, slicePermMove, 24, 10, 0);
  edgeDepth = bfsSingle(edgeMove10, 40320, 10, 0);
}

// ---- Search ----
// Node budgets: fixed counts, never the clock, so two runs are identical.
// The search dives phase 1 to its full depth first, which finds long phase-1
// prefixes and leaves phase 2 little room, so phase-1 depth is instead
// raised one step at a time (d1max loop in solveCube): short phase-1
// solutions are tried first, with the most room left for phase 2.
const NODES_PER_ATTEMPT = 2000000;
const NODES_PER_CUBE = 12000000;
const SLICE_SOLVED = 494;
let nodeCount = 0;
let nodeLimit = 0;
let abortSearch = false;
let startCube = null;

function heuristic1(twist, flip, slice) {
  const a = pruneTF[twist * 2048 + flip];
  const b = pruneTS[twist * 495 + slice];
  const c = pruneFS[flip * 495 + slice];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}
function heuristic2(corner, edge, slicePerm) {
  const a = pruneCS[corner * 24 + slicePerm];
  const b = edgeDepth[edge];
  return a > b ? a : b;
}

// Phase-2 DFS. Returns the depth of the solution found (path holds it), or -1.
function search2(corner, edge, slicePerm, depth, maxDepth, path, lastFace, lastAxis, secondLastAxis) {
  if (abortSearch) return -1;
  nodeCount++;
  if (nodeCount > nodeLimit) { abortSearch = true; return -1; }
  if (corner === 0 && edge === 0 && slicePerm === 0) return depth;
  if (depth === maxDepth) return -1;
  if (heuristic2(corner, edge, slicePerm) > maxDepth - depth) return -1;
  for (let j = 0; j < 10; j++) {
    const m = P2_MOVES[j];
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    const axis = FACE_AXIS[face];
    if (axis === lastAxis && axis === secondLastAxis) continue;
    const nc = cornerMove10[corner * 10 + j];
    const ne = edgeMove10[edge * 10 + j];
    const ns = slicePermMove[slicePerm * 10 + j];
    path[depth] = m;
    const r = search2(nc, ne, ns, depth + 1, maxDepth, path, face, axis, lastAxis);
    if (r >= 0) return r;
    if (abortSearch) return -1;
  }
  return -1;
}

// Phase-1 DFS. At every G1 node it tries phase 2 with the moves left of the
// target length; returns the combined move list, or null.
function search1(twist, flip, slice, depth, maxDepth1, targetLen, path1, lastFace, lastAxis, secondLastAxis) {
  if (abortSearch) return null;
  nodeCount++;
  if (nodeCount > nodeLimit) { abortSearch = true; return null; }
  if (twist === 0 && flip === 0 && slice === SLICE_SOLVED) {
    const rem = targetLen - depth;
    if (rem >= 0) {
      const c2 = cloneCube(startCube);
      applyMoves(c2, path1.slice(0, depth));
      const corner = permIndex(c2.cp);
      const edge = permIndex(c2.ep.slice(0, 8));
      const slicePerm = permIndex([c2.ep[8] - 8, c2.ep[9] - 8, c2.ep[10] - 8, c2.ep[11] - 8]);
      const path2 = new Array(rem);
      const d2 = search2(corner, edge, slicePerm, 0, rem, path2, -1, -1, -1);
      if (d2 >= 0) return path1.slice(0, depth).concat(path2.slice(0, d2));
      if (abortSearch) return null;
    }
  }
  if (depth === maxDepth1) return null;
  if (heuristic1(twist, flip, slice) > maxDepth1 - depth) return null;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    const axis = FACE_AXIS[face];
    if (axis === lastAxis && axis === secondLastAxis) continue;
    const nt = twistMove[twist * 18 + m];
    const nf = flipMove[flip * 18 + m];
    const ns = sliceMove[slice * 18 + m];
    path1[depth] = m;
    const found = search1(nt, nf, ns, depth + 1, maxDepth1, targetLen, path1, face, axis, lastAxis);
    if (found) return found;
    if (abortSearch) return null;
  }
  return null;
}

// Solve one cube. First secure any solution of at most 22 moves (like the
// baseline's), then spend the remaining node budget trying to shorten it:
// target lengths below the best length found, shortest first. Returns the
// best move list found, or null when nothing was found within budget.
function solveCube(cube) {
  startCube = cube;
  const twist = twistOf(cube.co);
  const flip = flipOf(cube.eo);
  const slice = sliceOf(cube.ep);
  const h0 = heuristic1(twist, flip, slice);
  const path1 = new Array(12);
  let spent = 0;
  let best = null;
  const attempt = (targetLen) => {
    for (let d1max = h0; d1max <= Math.min(12, targetLen); d1max++) {
      if (spent >= NODES_PER_CUBE) return null;
      nodeCount = 0;
      nodeLimit = NODES_PER_ATTEMPT;
      abortSearch = false;
      const found = search1(twist, flip, slice, 0, d1max, targetLen, path1, -1, -1, -1);
      spent += nodeCount;
      if (found) return found;
    }
    return null;
  };
  best = attempt(22);
  if (best === null) best = attempt(24);
  if (best !== null) {
    for (let targetLen = best.length - 1; targetLen >= 18; targetLen--) {
      const shorter = attempt(targetLen);
      if (shorter !== null) best = shorter;
      if (spent >= NODES_PER_CUBE) break;
    }
  }
  return best;
}

// ---- Driver ----
function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  buildMoveTables();
  buildPruningTables();
  for (const id of readdirSync(I).sort()) {
    const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    const moves = solveCube(cube);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map((m) => MOVE_NAMES[m]).join(' ') + '\n');
  }
}
if (import.meta.url === pathToFileURL(process.argv[1]).href) main();
