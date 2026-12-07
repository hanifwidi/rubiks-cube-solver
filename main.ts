// Rubik's Cube solver for make.fun bounty rubiks-cube-solver-01-run-20261206.
// Single file, Node 22, zero dependencies: reads /input/<id>/cube.txt (54-letter
// Kociemba facelet string), writes /output/<id>/solution.txt (HTM moves,
// whitespace separated). Fully deterministic: all search budgets are fixed
// node counts (never the clock or randomness), so two runs write identical bytes.
//
// Method: 6-view Sliding-G1 Kociemba two-phase solver with D4h symmetry &
// Twin-Leaf (X / X' = X2 * X) Phase-1 reduction:
// - 16-fold D4h symmetry compresses Phase-1 (flip, slice) into 64,430 classes;
//   a 4-bit nibble pruning table (64,430 x 2,187, ~70.5 MB) stores exact Phase-1
//   depths 0..8 (unvisited >= 9, covering 93.8% of states) with a 64 KB L1-cache
//   FlipSlice pre-filter.
// - Phase 2 uses exact (corner, slicePerm) and (edge8, slicePerm) pruning tables
//   with canonical move restrictions across the Phase-1/Phase-2 boundary.
// - Searches all 6 cube views (3 axes UD/RL/FB x forward/inverse) and allows
//   the G1 subgroup block to sit anywhere inside the solution via left pre-moves
//   P*C (lengths 0..5). Because X' = X2 * X with X2 in G1, non-G1 quarter turns
//   X and X' share identical Phase-1 coordinates and G1 solutions, halving both
//   pre-move/Phase-1 leaf enumeration and Phase-1 search work.
// - A deterministic two-pass global node pool shares budget across all cubes in
//   the set so short solutions (<= 15-16 moves) finish early and donate budget
//   to harder cubes while bounding total work safely under the 60 s wall budget.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

const FACES = 'URFDLB';
const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];

// Six clockwise quarter turns (U, R, F, D, L, B) in cubie form.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Phase-2 moves: U/D quarter & half turns, R/L/F/B half turns (10 moves).
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const IN_P2 = new Uint8Array(18);
for (const m of P2_MOVES) IN_P2[m] = 1;
const INV_MOVE = new Uint8Array(18);
for (let m = 0; m < 18; m++) INV_MOVE[m] = ((m / 3) | 0) * 3 + (2 - (m % 3));
const MOVE_FACE = Int8Array.from({ length: 18 }, (_, m) => (m / 3) | 0);
const P2_FACE = Int8Array.from(P2_MOVES.map((m) => (m / 3) | 0));
const TWIN_FACES = [1, 2, 4, 5]; // Non-G1 faces: R, F, L, B

// Canonical move transitions (no consecutive same face; opposite faces only U->D, R->L, F->B).
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const arr = [];
  for (let f = 0; f < 6; f++) if (last === 6 || (f !== last && f !== last - 3)) for (let p = 0; p < 3; p++) arr.push(f * 3 + p);
  return Int8Array.from(arr);
});
// Last Phase-1 move (rem === 0): only representative X = f*3 for non-G1 faces (X' = X*X2 tested on G1 hit).
const NEXT1_LAST_TWIN = Array.from({ length: 7 }, (_, last) => {
  const arr = [];
  for (const f of TWIN_FACES) if (last === 6 || (f !== last && f !== last - 3)) arr.push(f * 3);
  return Int8Array.from(arr);
});
// Pre-move sequences built right-to-left (canonical opposite order so reversed sequence is canonical).
const NEXT_PRE = Array.from({ length: 7 }, (_, last) => {
  const arr = [];
  for (let f = 0; f < 6; f++) if (last === 6 || (f !== last && f !== last + 3)) for (let p = 0; p < 3; p++) arr.push(f * 3 + p);
  return Int8Array.from(arr);
});
const NEXT_PRE_TWIN = Array.from({ length: 7 }, (_, last) => {
  const arr = [];
  for (const f of TWIN_FACES) if (last === 6 || (f !== last && f !== last + 3)) arr.push(f * 3);
  return Int8Array.from(arr);
});
const NEXT2 = Array.from({ length: 7 }, (_, last) => {
  const arr = [];
  for (let j = 0; j < 10; j++) {
    const f = (P2_MOVES[j] / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) arr.push(j);
  }
  return Int8Array.from(arr);
});

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = Array.from({ length: 13 }, (_, n) => Int32Array.from({ length: 5 }, (_, k) => {
  if (k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}));

// ---- Cubie model & facelet codec ----
function solvedCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function mulCubie(A, B) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const f = B.cp[to]; cp[to] = A.cp[f]; co[to] = (A.co[f] + B.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const f = B.ep[to]; ep[to] = A.ep[f]; eo[to] = (A.eo[f] + B.eo[to]) & 1; }
  return { cp, co, ep, eo };
}
function invCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}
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
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b), o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}
function simplifyMoves(moves) {
  const st = [];
  for (const m of moves) {
    let cur = m;
    while (st.length > 0) {
      const top = st[st.length - 1];
      const ft = (top / 3) | 0, fc = (cur / 3) | 0;
      if (ft === fc) {
        const p = ((top % 3) + 1 + (cur % 3) + 1) % 4;
        st.pop();
        if (p === 0) { cur = -1; break; }
        cur = ft * 3 + (p - 1);
      } else if (st.length >= 2 && ((st[st.length - 2] / 3) | 0) === fc && (ft % 3) === (fc % 3)) {
        const prev = st[st.length - 2];
        const p = ((prev % 3) + 1 + (cur % 3) + 1) % 4;
        st.pop();
        st.pop();
        if (p !== 0) st.push(fc * 3 + (p - 1));
        cur = top;
      } else break;
    }
    if (cur >= 0) st.push(cur);
  }
  return st;
}

// ---- 3D symmetry group (D4h 16-fold UD-axis symmetry + S_URF3 3-axis rotation) ----
const FACE_VEC = { U: [0, 1, 0], D: [0, -1, 0], R: [1, 0, 0], L: [-1, 0, 0], F: [0, 0, 1], B: [0, 0, -1] };
const vecToFace = (v) => Object.entries(FACE_VEC).find(([, u]) => u[0] === v[0] && u[1] === v[1] && u[2] === v[2])[0];
const matVec = (M, v) => [M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2], M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2], M[2][0] * v[0] + M[2][1] * v[1] + M[2][2] * v[2]];
const matMul = (A, B) => Array.from({ length: 3 }, (_, i) => Array.from({ length: 3 }, (_, j) => A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j]));
const matDet = (M) => M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0]) + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]);
const matEq = (A, B) => A.every((r, i) => r.every((v, j) => v === B[i][j]));

function symFromMatrix(M) {
  const det = matDet(M);
  const faceMap = {};
  for (const f of FACES) faceMap[f] = vecToFace(matVec(M, FACE_VEC[f]));
  const cp = new Int8Array(8), co = new Int8Array(8);
  for (let i = 0; i < 8; i++) {
    const s = CORNER_COLOR[i], mapped = faceMap[s[0]] + faceMap[s[1]] + faceMap[s[2]];
    for (let cand = 0; cand < 8; cand++) {
      const t = CORNER_COLOR[cand];
      if (t.includes(mapped[0]) && t.includes(mapped[1]) && t.includes(mapped[2])) { cp[i] = cand; co[i] = t.indexOf(mapped[0]); break; }
    }
  }
  const ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 12; i++) {
    const s = EDGE_COLOR[i], mapped = faceMap[s[0]] + faceMap[s[1]];
    for (let cand = 0; cand < 12; cand++) {
      const t = EDGE_COLOR[cand];
      if (t[0] === mapped[0] && t[1] === mapped[1]) { ep[i] = cand; eo[i] = 0; break; }
      if (t[0] === mapped[1] && t[1] === mapped[0]) { ep[i] = cand; eo[i] = 1; break; }
    }
  }
  const moveMap = new Int8Array(18);
  for (let f = 0; f < 6; f++) {
    const nf = FACES.indexOf(faceMap[FACES[f]]);
    for (let p = 0; p < 3; p++) moveMap[f * 3 + p] = nf * 3 + (det > 0 ? p : 2 - p);
  }
  return { M, det, cp, co, ep, eo, moveMap };
}
function conjCube(C, S) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const d = S.det;
  for (let to = 0; to < 8; to++) {
    const piece = C.cp[to];
    cp[S.cp[to]] = S.cp[piece];
    co[S.cp[to]] = ((d * C.co[to] + S.co[to] - S.co[piece]) % 3 + 3) % 3;
  }
  for (let to = 0; to < 12; to++) {
    const piece = C.ep[to];
    ep[S.ep[to]] = S.ep[piece];
    eo[S.ep[to]] = (C.eo[to] + S.eo[to] + S.eo[piece]) & 1;
  }
  return { cp, co, ep, eo };
}

const M_ID = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
const M_U4 = [[0, 0, 1], [0, 1, 0], [-1, 0, 0]];
const M_F2 = [[-1, 0, 0], [0, -1, 0], [0, 0, 1]];
const M_LR2 = [[-1, 0, 0], [0, 1, 0], [0, 0, 1]];
const M_URF3 = [[0, 1, 0], [0, 0, 1], [1, 0, 0]];
const AXES_SYM = [symFromMatrix(M_ID), symFromMatrix(M_URF3), symFromMatrix(matMul(M_URF3, M_URF3))];
const AXIS_INV_MOVE = [AXES_SYM[0].moveMap, AXES_SYM[2].moveMap, AXES_SYM[1].moveMap];

const D4H = [];
for (let u = 0; u < 4; u++) {
  let mu = M_ID;
  for (let k = 0; k < u; k++) mu = matMul(M_U4, mu);
  for (let f = 0; f < 2; f++) {
    const muf = f ? matMul(M_F2, mu) : mu;
    for (let lr = 0; lr < 2; lr++) D4H.push(symFromMatrix(lr ? matMul(M_LR2, muf) : muf));
  }
}
const symMult = new Uint8Array(256), symInv = new Uint8Array(16), symMove = new Uint8Array(16 * 18);
for (let a = 0; a < 16; a++) {
  for (let m = 0; m < 18; m++) symMove[a * 18 + m] = D4H[a].moveMap[m];
  for (let b = 0; b < 16; b++) {
    const prod = matMul(D4H[a].M, D4H[b].M);
    const idx = D4H.findIndex((s) => matEq(s.M, prod));
    symMult[a * 16 + b] = idx;
    if (idx === 0) symInv[a] = b;
  }
}

const MOVE_CUBIES = Array.from({ length: 18 }, (_, m) => {
  let c = solvedCube();
  const b = BASIC[(m / 3) | 0];
  for (let k = 0; k <= (m % 3); k++) c = mulCubie(c, b);
  return c;
});
const MOVE_CP = new Int8Array(18 * 8), MOVE_CO = new Int8Array(18 * 8);
const MOVE_EP = new Int8Array(18 * 12), MOVE_EO = new Int8Array(18 * 12);
for (let m = 0; m < 18; m++) {
  for (let i = 0; i < 8; i++) { MOVE_CP[m * 8 + i] = MOVE_CUBIES[m].cp[i]; MOVE_CO[m * 8 + i] = MOVE_CUBIES[m].co[i]; }
  for (let i = 0; i < 12; i++) { MOVE_EP[m * 12 + i] = MOVE_CUBIES[m].ep[i]; MOVE_EO[m * 12 + i] = MOVE_CUBIES[m].eo[i]; }
}
const FACE_SLICE_PIECES = {};
const FACE_FLIP_PIECES = {};
for (const f of TWIN_FACES) {
  const m = f * 3;
  const sp = [], fp = [];
  for (let p = 0; p < 12; p++) {
    if (MOVE_EP[m * 12 + p] >= 8) sp.push(p);
    if (MOVE_EO[m * 12 + p] === 1) fp.push(p);
  }
  FACE_SLICE_PIECES[f] = Int8Array.from(sp);
  FACE_FLIP_PIECES[f] = Int8Array.from(fp);
}

// ---- Coordinates ----
const SLICE_SOLVED = 494;
function permIndex8(p) {
  let idx = 0;
  for (let i = 0; i < 7; i++) {
    let c = 0;
    const pi = p[i];
    for (let j = i + 1; j < 8; j++) if (p[j] < pi) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
function permIndex4(p) {
  let idx = 0;
  for (let i = 0; i < 3; i++) {
    let c = 0;
    const pi = p[i];
    for (let j = i + 1; j < 4; j++) if (p[j] < pi) c++;
    idx += c * FACT[3 - i];
  }
  return idx;
}
function twistOf(co) { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; }
function flipOf(eo) { let f = 0; for (let i = 10; i >= 0; i--) f = (f << 1) | eo[i]; return f; }
function sliceOf(ep) { let ns = 0, k = 1; for (let i = 0; i < 12; i++) if (ep[i] >= 8) ns += BINOM[i][k++]; return ns; }
function sliceFullOf(ep) {
  let ns = 0, k = 1;
  const sp = [0, 0, 0, 0];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { ns += BINOM[i][k]; sp[k - 1] = ep[i] - 8; k++; }
  return ns * 24 + permIndex4(sp);
}
function sliceFrom4(a, b, c, d) {
  let t;
  if (a > b) { t = a; a = b; b = t; }
  if (c > d) { t = c; c = d; d = t; }
  if (a > c) { t = a; a = c; c = t; }
  if (b > d) { t = b; b = d; d = t; }
  if (b > c) { t = b; b = c; c = t; }
  return a + BINOM[b][2] + BINOM[c][3] + BINOM[d][4];
}
function verifySolution(cube, moves) {
  let cur = cube;
  for (let i = 0; i < moves.length; i++) cur = mulCubie(cur, MOVE_CUBIES[moves[i]]);
  return isSolved(cur);
}

// ---- Move & Pruning Tables (built once at startup) ----
const P1_BUILD_DEPTH = 8;
const P1_UNVISITED_LB = P1_BUILD_DEPTH + 1; // 9 (93.8% of all Phase-1 states have exact dist >= 9)
let twistMove, flipMove, sliceMove, cornerMove, cornerMove10, edgeMove10, slicePermMove, sliceFullMove;
let twistConj, rawToSymFS, fsMove, fsSelfSym, pruneFS_sym, pruneP1, pruneCS, pruneES;
let GOAL_FS_CLS = 0;

function buildTables() {
  twistMove = new Uint16Array(2187 * 18);
  flipMove = new Uint16Array(2048 * 18);
  sliceMove = new Uint16Array(495 * 18);
  sliceFullMove = new Uint16Array(11880 * 18);
  cornerMove = new Uint16Array(40320 * 18);
  cornerMove10 = new Uint16Array(40320 * 10);
  edgeMove10 = new Uint16Array(40320 * 10);
  slicePermMove = new Uint8Array(24 * 10);

  {
    const co0 = new Int8Array(8);
    for (let t = 0; t < 2187; t++) {
      let x = t, sum = 0;
      for (let i = 0; i < 7; i++) { co0[i] = x % 3; x = (x / 3) | 0; sum += co0[i]; }
      co0[7] = (3 - (sum % 3)) % 3;
      const base = t * 18;
      for (let m = 0; m < 18; m++) {
        const b = MOVE_CUBIES[m];
        let nt = 0;
        for (let i = 6; i >= 0; i--) nt = nt * 3 + ((co0[b.cp[i]] + b.co[i]) % 3);
        twistMove[base + m] = nt;
      }
    }
  }
  {
    const eo0 = new Int8Array(12);
    for (let f = 0; f < 2048; f++) {
      let x = f, s = 0;
      for (let i = 0; i < 11; i++) { eo0[i] = x & 1; x >>= 1; s ^= eo0[i]; }
      eo0[11] = s;
      const base = f * 18;
      for (let m = 0; m < 18; m++) {
        const b = MOVE_CUBIES[m];
        let nf = 0;
        for (let i = 10; i >= 0; i--) nf = (nf << 1) | ((eo0[b.ep[i]] ^ b.eo[i]) & 1);
        flipMove[base + m] = nf;
      }
    }
  }
  {
    const e0 = new Int8Array(12), sp0 = new Int8Array(4), elems = new Int8Array(4), sp2 = new Int8Array(4), pos = new Int8Array(4);
    for (let s = 0; s < 495; s++) {
      let rem = s;
      for (let k = 3; k >= 0; k--) {
        let n = k;
        while (BINOM[n + 1][k + 1] <= rem) n++;
        pos[k] = n;
        rem -= BINOM[n][k + 1];
      }
      for (let p = 0; p < 24; p++) {
        e0.fill(-1);
        for (let i = 0; i < 4; i++) elems[i] = i;
        let r2 = p;
        for (let i = 0; i < 4; i++) {
          const f = FACT[3 - i], q = (r2 / f) | 0;
          r2 -= q * f;
          sp0[i] = elems[q];
          for (let j = q; j < 3 - i; j++) elems[j] = elems[j + 1];
        }
        for (let i = 0; i < 4; i++) e0[pos[i]] = sp0[i];
        const base = (s * 24 + p) * 18;
        for (let m = 0; m < 18; m++) {
          const ep = MOVE_CUBIES[m].ep;
          let ns = 0, k = 1;
          for (let i = 0; i < 12; i++) {
            const v = e0[ep[i]];
            if (v >= 0) { ns += BINOM[i][k]; sp2[k - 1] = v; k++; }
          }
          if (p === 0) sliceMove[s * 18 + m] = ns;
          sliceFullMove[base + m] = ns * 24 + permIndex4(sp2);
        }
      }
    }
    for (let p = 0; p < 24; p++) {
      const base = (SLICE_SOLVED * 24 + p) * 18;
      for (let j = 0; j < 10; j++) slicePermMove[p * 10 + j] = sliceFullMove[base + P2_MOVES[j]] - SLICE_SOLVED * 24;
    }
  }
  {
    const arr = new Int8Array(8), tmp = new Int8Array(8), elems = new Int8Array(8), e12 = new Int8Array(12);
    for (let p = 0; p < 40320; p++) {
      for (let i = 0; i < 8; i++) elems[i] = i;
      let rem = p;
      for (let i = 0; i < 8; i++) {
        const f = FACT[7 - i], q = (rem / f) | 0;
        rem -= q * f;
        arr[i] = elems[q];
        for (let j = q; j < 7 - i; j++) elems[j] = elems[j + 1];
      }
      const base18 = p * 18, base10 = p * 10;
      for (let m = 0; m < 18; m++) {
        const bcp = MOVE_CUBIES[m].cp;
        for (let i = 0; i < 8; i++) tmp[i] = arr[bcp[i]];
        cornerMove[base18 + m] = permIndex8(tmp);
      }
      for (let j = 0; j < 10; j++) cornerMove10[base10 + j] = cornerMove[base18 + P2_MOVES[j]];
      for (let i = 0; i < 8; i++) e12[i] = arr[i];
      for (let i = 8; i < 12; i++) e12[i] = i;
      for (let j = 0; j < 10; j++) {
        const bep = MOVE_CUBIES[P2_MOVES[j]].ep;
        for (let i = 0; i < 8; i++) tmp[i] = e12[bep[i]];
        edgeMove10[base10 + j] = permIndex8(tmp);
      }
    }
  }

  twistConj = new Uint16Array(2187 * 16);
  {
    const co0 = new Int8Array(8), co2 = new Int8Array(8);
    for (let t = 0; t < 2187; t++) {
      let x = t, sum = 0;
      for (let i = 0; i < 7; i++) { co0[i] = x % 3; x = (x / 3) | 0; sum += co0[i]; }
      co0[7] = (3 - (sum % 3)) % 3;
      for (let s = 0; s < 16; s++) {
        const S = D4H[s], d = S.det;
        for (let to = 0; to < 8; to++) co2[S.cp[to]] = d > 0 ? co0[to] : (co0[to] === 0 ? 0 : 3 - co0[to]);
        let nt = 0;
        for (let i = 6; i >= 0; i--) nt = nt * 3 + co2[i];
        twistConj[t * 16 + s] = nt;
      }
    }
  }

  // Build 64,430 D4h FlipSlice symmetry classes
  rawToSymFS = new Int32Array(2048 * 495).fill(-1);
  const symToRawFS = new Int32Array(64430);
  fsSelfSym = new Uint16Array(64430);
  let numFS = 0;
  {
    const eo0 = new Uint8Array(12), set0 = new Uint8Array(12), eo2 = new Uint8Array(12), set2 = new Uint8Array(12);
    const sConj = new Uint16Array(16);
    for (let s = 0; s < 495; s++) {
      set0.fill(0);
      let rem = s;
      for (let k = 3; k >= 0; k--) {
        let n = k;
        while (BINOM[n + 1][k + 1] <= rem) n++;
        set0[n] = 1;
        rem -= BINOM[n][k + 1];
      }
      for (let sym = 0; sym < 16; sym++) {
        const Sep = D4H[sym].ep;
        set2.fill(0);
        for (let i = 0; i < 12; i++) if (set0[i]) set2[Sep[i]] = 1;
        let ns = 0, k = 1;
        for (let i = 0; i < 12; i++) if (set2[i]) ns += BINOM[i][k++];
        sConj[sym] = ns;
      }
      for (let f = 0; f < 2048; f++) {
        const raw0 = f * 495 + s;
        if (rawToSymFS[raw0] !== -1) continue;
        let x = f, par = 0;
        for (let i = 0; i < 11; i++) { eo0[i] = x & 1; x >>= 1; par ^= eo0[i]; }
        eo0[11] = par;
        const cls = numFS++;
        symToRawFS[cls] = raw0;
        let selfMask = 0;
        for (let sym = 0; sym < 16; sym++) {
          const S = D4H[sym], Sep = S.ep, fsBit = S.eo[8];
          for (let to = 0; to < 12; to++) eo2[Sep[to]] = eo0[to] ^ (fsBit & (set0[to] ^ (to >= 8 ? 1 : 0)));
          let nf = 0;
          for (let i = 10; i >= 0; i--) nf = (nf << 1) | eo2[i];
          const raw2 = nf * 495 + sConj[sym];
          if (raw2 === raw0) selfMask |= (1 << sym);
          if (rawToSymFS[raw2] === -1) rawToSymFS[raw2] = (cls << 4) | symInv[sym];
        }
        fsSelfSym[cls] = selfMask;
      }
    }
  }
  fsMove = new Int32Array(64430 * 18);
  for (let cls = 0; cls < 64430; cls++) {
    const raw = symToRawFS[cls], f = (raw / 495) | 0, s = raw % 495;
    const fBase = f * 18, sBase = s * 18, outBase = cls * 18;
    for (let m = 0; m < 18; m++) fsMove[outBase + m] = rawToSymFS[flipMove[fBase + m] * 495 + sliceMove[sBase + m]];
  }

  // BFS starts at GOAL state: flip = 0, slice = 494 (SLICE_SOLVED), twist = 0.
  GOAL_FS_CLS = rawToSymFS[SLICE_SOLVED] >> 4;
  pruneFS_sym = new Uint8Array(64430).fill(255);
  {
    const q = new Int32Array(64430);
    let head = 0, tail = 0;
    pruneFS_sym[GOAL_FS_CLS] = 0;
    q[tail++] = GOAL_FS_CLS;
    while (head < tail) {
      const cls = q[head++], d = pruneFS_sym[cls] + 1, base = cls * 18;
      for (let m = 0; m < 18; m++) {
        const ncls = fsMove[base + m] >> 4;
        if (pruneFS_sym[ncls] === 255) { pruneFS_sym[ncls] = d; q[tail++] = ncls; }
      }
    }
  }

  // 4-bit nibble pruning table for Phase-1 (FlipSlice x Twist), depths 0..8 (unvisited = 15 -> >= 9)
  const N_P1 = 64430 * 2187;
  pruneP1 = new Uint8Array((N_P1 + 1) >> 1).fill(0xff);
  const goalIdx = GOAL_FS_CLS * 2187;
  pruneP1[goalIdx >> 1] = (goalIdx & 1) ? (pruneP1[goalIdx >> 1] & 0x0f) : (pruneP1[goalIdx >> 1] & 0xf0);
  let frontier = new Int32Array([(GOAL_FS_CLS << 12) | 0]);
  for (let d = 0; d < P1_BUILD_DEPTH; d++) {
    const storeNext = d + 1 < P1_BUILD_DEPTH;
    let nextBuf = storeNext ? new Int32Array(Math.min(850000, Math.max(1024, frontier.length * 13))) : null;
    let nextLen = 0;
    const nd = d + 1;
    const fLen = frontier.length;
    for (let fi = 0; fi < fLen; fi++) {
      const packed = frontier[fi];
      const cls = packed >>> 12;
      const tw = packed & 4095;
      const fBase = cls * 18, tBase = tw * 18;
      for (let m = 0; m < 18; m++) {
        const enc = fsMove[fBase + m];
        const ncls = enc >> 4;
        const ntw = twistConj[twistMove[tBase + m] * 16 + (enc & 15)];
        const nidx = ncls * 2187 + ntw;
        const b = nidx >> 1, sh = (nidx & 1) << 2;
        if (((pruneP1[b] >> sh) & 15) === 15) {
          pruneP1[b] = (pruneP1[b] & (0xf0 >> sh)) | (nd << sh);
          if (storeNext) {
            if (nextLen === nextBuf.length) { const g = new Int32Array(nextBuf.length * 2); g.set(nextBuf); nextBuf = g; }
            nextBuf[nextLen++] = (ncls << 12) | ntw;
          }
          const mask = fsSelfSym[ncls];
          if (mask !== 1) {
            for (let s = 1; s < 16; s++) {
              if (mask & (1 << s)) {
                const ntw2 = twistConj[ntw * 16 + s];
                const nidx2 = ncls * 2187 + ntw2;
                const b2 = nidx2 >> 1, sh2 = (nidx2 & 1) << 2;
                if (((pruneP1[b2] >> sh2) & 15) === 15) {
                  pruneP1[b2] = (pruneP1[b2] & (0xf0 >> sh2)) | (nd << sh2);
                  if (storeNext) {
                    if (nextLen === nextBuf.length) { const g = new Int32Array(nextBuf.length * 2); g.set(nextBuf); nextBuf = g; }
                    nextBuf[nextLen++] = (ncls << 12) | ntw2;
                  }
                }
              }
            }
          }
        }
      }
    }
    frontier = storeNext ? nextBuf.subarray(0, nextLen) : null;
  }

  // Exact Phase-2 pruning tables: (corner, slicePerm) and (edge8, slicePerm)
  function bfsP2(tabA) {
    const size = 40320 * 24;
    const dist = new Uint8Array(size).fill(255);
    const q = new Int32Array(size);
    let head = 0, tail = 0;
    dist[0] = 0;
    q[tail++] = 0;
    while (head < tail) {
      const cur = q[head++], d = dist[cur] + 1;
      const a = (cur / 24) | 0, b = cur - a * 24;
      const baseA = a * 10, baseB = b * 10;
      for (let j = 0; j < 10; j++) {
        const idx = tabA[baseA + j] * 24 + slicePermMove[baseB + j];
        if (dist[idx] === 255) { dist[idx] = d; q[tail++] = idx; }
      }
    }
    return dist;
  }
  pruneCS = bfsP2(cornerMove10);
  pruneES = bfsP2(edgeMove10);
}

// ---- Search (Twin-Leaf Sliding-G1 + Deterministic Two-Pass Global Budget) ----
const NODES_PER_CUBE_BUDGET = 6000000; // 60M total across a 10-cube set (~10-15 s wall)
const PASS1_BUDGET = 2500000;
const CHUNK_SIZE = 2500000;
const MAX_P2_DEPTH = 10;
const P2_PER_HIT_CAP = 5000;
const P4_MAX_H = 8;
const P5_MAX_H = 8;

const path1 = new Int8Array(32);
const path2 = new Int8Array(32);
const epBufA = new Int8Array(12), epBufB = new Int8Array(12);
const cpTmpA = new Int8Array(8), cpTmpB = new Int8Array(8);
const epTmpA = new Int8Array(12), epTmpB = new Int8Array(12);
const ep0_1 = new Int8Array(12), ep0_2 = new Int8Array(12);
const cStack1 = new Uint16Array(32), sfStack1 = new Uint16Array(32);
const cStack2 = new Uint16Array(32), sfStack2 = new Uint16Array(32);
const preCP = Array.from({ length: 6 }, () => new Int8Array(8));
const preCO = Array.from({ length: 6 }, () => new Int8Array(8));
const preEP = Array.from({ length: 6 }, () => new Int8Array(12));
const preEO = Array.from({ length: 6 }, () => new Int8Array(12));
const edgePos = new Int8Array(12);

function evalTwinLeaves(vi, depth, lastFace, packed, maxH, pushEnt) {
  const sCP = preCP[depth], sCO = preCO[depth], sEP = preEP[depth], sEO = preEO[depth];
  const sFlip = flipOf(sEO);
  for (let i = 0; i < 12; i++) edgePos[sEP[i]] = i;
  const shift = depth * 5;
  const targetP = depth + 1;
  const next = NEXT_PRE_TWIN[lastFace];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    const f = (m / 3) | 0;
    const sp = FACE_SLICE_PIECES[f];
    const ns = sliceFrom4(edgePos[sp[0]], edgePos[sp[1]], edgePos[sp[2]], edgePos[sp[3]]);
    let nf = sFlip;
    const fp = FACE_FLIP_PIECES[f];
    if (fp.length > 0) {
      const p0 = edgePos[fp[0]], p1 = edgePos[fp[1]], p2 = edgePos[fp[2]], p3 = edgePos[fp[3]];
      if (p0 < 11) nf ^= (1 << p0);
      if (p1 < 11) nf ^= (1 << p1);
      if (p2 < 11) nf ^= (1 << p2);
      if (p3 < 11) nf ^= (1 << p3);
    }
    const enc = rawToSymFS[nf * 495 + ns];
    const fsCls = enc >> 4;
    if (pruneFS_sym[fsCls] > maxH) continue;
    const cBase = m * 8;
    let twRaw = 0;
    for (let i = 6; i >= 0; i--) {
      let o = MOVE_CO[cBase + sCP[i]] + sCO[i];
      if (o >= 3) o -= 3;
      twRaw = twRaw * 3 + o;
    }
    const sym = enc & 15;
    const tw = twistConj[twRaw * 16 + sym];
    const idx = fsCls * 2187 + tw;
    const nib = (pruneP1[idx >> 1] >> ((idx & 1) << 2)) & 15;
    const h0 = nib === 15 ? P1_UNVISITED_LB : nib;
    if (h0 <= maxH) pushEnt(vi, targetP, h0, packed | (m << shift), enc, tw);
  }
}

function createCubeState(cube) {
  const invC = invCube(cube);
  const views = [];
  for (let a = 0; a < 3; a++) {
    for (let inv = 0; inv < 2; inv++) {
      const vc = conjCube(inv ? invC : cube, AXES_SYM[a]);
      views.push({
        a, inv,
        cp: Int8Array.from(vc.cp), co: Int8Array.from(vc.co),
        ep: Int8Array.from(vc.ep), eo: Int8Array.from(vc.eo),
      });
    }
  }
  const rawBuckets = Array.from({ length: 6 }, () => Array.from({ length: 10 }, () => [[], [], [], [], [], []]));
  const buckets = Array.from({ length: 6 }, () => Array.from({ length: 10 }, () => []));
  const state = {
    origCube: cube,
    views, rawBuckets, buckets,
    entCount: 0,
    entView: new Uint8Array(16000),
    entMoves: new Int32Array(16000),
    entFS: new Int32Array(16000),
    entTW: new Int32Array(16000),
    hasP5: false,
    bestLen: isSolved(cube) ? 0 : 28,
    bestMoves: isSolved(cube) ? [] : null,
    spent: 0,
    queue: [],
    nextS: 0,
    curTask: null,
    curH: 0,
    curIdx: 0,
    curTaskNodes: 0,
    done: isSolved(cube),
  };

  const pushEnt = (vi, p, h0, packed, fsEnc, tw) => {
    if (state.entCount === state.entView.length) {
      const n = state.entView.length * 2;
      const nv = new Uint8Array(n); nv.set(state.entView); state.entView = nv;
      const nm = new Int32Array(n); nm.set(state.entMoves); state.entMoves = nm;
      const nf = new Int32Array(n); nf.set(state.entFS); state.entFS = nf;
      const nt = new Int32Array(n); nt.set(state.entTW); state.entTW = nt;
    }
    const id = state.entCount++;
    state.entView[id] = vi;
    state.entMoves[id] = packed;
    state.entFS[id] = fsEnc;
    state.entTW[id] = tw;
    rawBuckets[p][h0][vi].push(id);
  };
  state.pushEnt = pushEnt;

  const finalizeP = (p) => {
    for (let h = 0; h < 10; h++) {
      const byV = rawBuckets[p][h];
      const out = buckets[p][h];
      out.length = 0;
      let maxLen = 0;
      for (let vi = 0; vi < 6; vi++) if (byV[vi].length > maxLen) maxLen = byV[vi].length;
      for (let i = 0; i < maxLen; i++) {
        for (let vi = 0; vi < 6; vi++) if (i < byV[vi].length) out.push(byV[vi][i]);
      }
      rawBuckets[p][h] = null;
    }
  };
  state.finalizeP = finalizeP;

  if (state.done) return state;

  const MAX_H_LEAF = [9, 9, 9, P4_MAX_H];
  function dfs03(vi, depth, lastFace, packed) {
    evalTwinLeaves(vi, depth, lastFace, packed, MAX_H_LEAF[depth], pushEnt);
    if (depth === 3) return;
    const next = NEXT_PRE[lastFace];
    const sCP = preCP[depth], sCO = preCO[depth], sEP = preEP[depth], sEO = preEO[depth];
    const dCP = preCP[depth + 1], dCO = preCO[depth + 1], dEP = preEP[depth + 1], dEO = preEO[depth + 1];
    const shift = depth * 5;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const cBase = m * 8, eBase = m * 12;
      for (let i = 0; i < 8; i++) {
        const p = sCP[i];
        dCP[i] = MOVE_CP[cBase + p];
        let o = MOVE_CO[cBase + p] + sCO[i];
        if (o >= 3) o -= 3;
        dCO[i] = o;
      }
      for (let i = 0; i < 12; i++) {
        const p = sEP[i];
        dEP[i] = MOVE_EP[eBase + p];
        dEO[i] = MOVE_EO[eBase + p] ^ sEO[i];
      }
      dfs03(vi, depth + 1, MOVE_FACE[m], packed | (m << shift));
    }
  }

  for (let vi = 0; vi < 6; vi++) {
    const v = views[vi];
    const enc0 = rawToSymFS[flipOf(v.eo) * 495 + sliceOf(v.ep)];
    const cls0 = enc0 >> 4, sym0 = enc0 & 15;
    const tw0 = twistConj[twistOf(v.co) * 16 + sym0];
    const idx0 = cls0 * 2187 + tw0;
    const nib0 = (pruneP1[idx0 >> 1] >> ((idx0 & 1) << 2)) & 15;
    pushEnt(vi, 0, nib0 === 15 ? P1_UNVISITED_LB : nib0, 0, enc0, tw0);

    preCP[0].set(v.cp); preCO[0].set(v.co); preEP[0].set(v.ep); preEO[0].set(v.eo);
    dfs03(vi, 0, 6, 0);
  }
  for (let p = 0; p <= 4; p++) finalizeP(p);
  return state;
}

function ensureP5(state) {
  if (state.hasP5) return 0;
  state.hasP5 = true;
  const pushEnt = state.pushEnt;
  let leaves = 0;
  function dfs4(vi, depth, lastFace, packed) {
    if (depth === 4) {
      leaves += NEXT_PRE_TWIN[lastFace].length;
      evalTwinLeaves(vi, 4, lastFace, packed, P5_MAX_H, pushEnt);
      return;
    }
    const next = NEXT_PRE[lastFace];
    const sCP = preCP[depth], sCO = preCO[depth], sEP = preEP[depth], sEO = preEO[depth];
    const dCP = preCP[depth + 1], dCO = preCO[depth + 1], dEP = preEP[depth + 1], dEO = preEO[depth + 1];
    const shift = depth * 5;
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      const cBase = m * 8, eBase = m * 12;
      for (let i = 0; i < 8; i++) {
        const p = sCP[i];
        dCP[i] = MOVE_CP[cBase + p];
        let o = MOVE_CO[cBase + p] + sCO[i];
        if (o >= 3) o -= 3;
        dCO[i] = o;
      }
      for (let i = 0; i < 12; i++) {
        const p = sEP[i];
        dEP[i] = MOVE_EP[eBase + p];
        dEO[i] = MOVE_EO[eBase + p] ^ sEO[i];
      }
      dfs4(vi, depth + 1, MOVE_FACE[m], packed | (m << shift));
    }
  }
  for (let vi = 0; vi < 6; vi++) {
    const v = state.views[vi];
    preCP[0].set(v.cp); preCO[0].set(v.co); preEP[0].set(v.ep); preEO[0].set(v.eo);
    dfs4(vi, 0, 6, 0);
  }
  state.finalizeP(5);
  const charge = leaves * 2;
  state.spent += charge;
  return charge;
}

function enqueueS(state, S, hasP5) {
  const maxP = Math.min(hasP5 ? 5 : 4, S >> 1);
  for (let p = maxP; p >= 0; p--) {
    const cap = S >= 13 ? 2500000 : 1e9;
    state.queue.push({ S, p, cap });
  }
}

function runChunk(state, chunkBudget, allowP5, stopAtLen) {
  if (state.done || state.bestLen <= stopAtLen) return 0;
  let extraCharge = 0;
  if (allowP5 && !state.hasP5 && state.nextS >= 10) {
    extraCharge = ensureP5(state);
    const missed = [];
    for (let rs = 10; rs < state.nextS && rs < state.bestLen; rs++) {
      missed.push({ S: rs, p: 5, cap: rs >= 13 ? 2500000 : 1e9 });
    }
    if (missed.length > 0) state.queue.unshift(...missed);
  }

  let chunkNodes = 0;
  let chunkAbort = false;
  let taskAbort = false;
  let curTaskCap = 1e9;
  let curTaskUsed = 0;
  let validCS1 = 0, validCS2 = 0;
  let entryReady = false;
  let curViewObj = null, curPLen = 0, curPacked = 0, curSVal = 0;
  let p2HitNodes = 0, p2HitLimit = 0, p2HitAbort = false;

  function search2(corner, edge, sp, depth, togo, lastFace) {
    if (togo === 0) return corner === 0 && edge === 0 && sp === 0;
    const next = NEXT2[lastFace];
    const cBase = corner * 10, eBase = edge * 10, sBase = sp * 10;
    const rem = togo - 1;
    for (let k = 0; k < next.length; k++) {
      if (++p2HitNodes > p2HitLimit) { p2HitAbort = true; return false; }
      ++curTaskUsed;
      if (++chunkNodes > chunkBudget) { chunkAbort = true; return false; }
      if (curTaskUsed > curTaskCap) { taskAbort = true; return false; }
      const j = next[k];
      const ns = slicePermMove[sBase + j];
      const nc = cornerMove10[cBase + j];
      if (pruneCS[nc * 24 + ns] > rem) continue;
      const ne = edgeMove10[eBase + j];
      if (pruneES[ne * 24 + ns] > rem) continue;
      path2[depth] = P2_MOVES[j];
      if (rem === 0) return true;
      if (search2(nc, ne, ns, depth + 1, rem, P2_FACE[j])) return true;
      if (chunkAbort || taskAbort || p2HitAbort) return false;
    }
    return false;
  }

  function prepareEntry() {
    entryReady = true;
    let sCP = curViewObj.cp, dCP = cpTmpA;
    let sEP = curViewObj.ep, dEP = epTmpA;
    if (curPLen === 0) {
      cStack1[0] = permIndex8(sCP);
      sfStack1[0] = sliceFullOf(sEP);
      ep0_1.set(sEP);
      validCS1 = 0;
      return;
    }
    for (let step = 0; step < curPLen - 1; step++) {
      const m = (curPacked >> (step * 5)) & 31;
      const cBase = m * 8, eBase = m * 12;
      for (let i = 0; i < 8; i++) dCP[i] = MOVE_CP[cBase + sCP[i]];
      for (let i = 0; i < 12; i++) dEP[i] = MOVE_EP[eBase + sEP[i]];
      sCP = dCP; dCP = (dCP === cpTmpA) ? cpTmpB : cpTmpA;
      sEP = dEP; dEP = (dEP === epTmpA) ? epTmpB : epTmpA;
    }
    const m1 = (curPacked >> ((curPLen - 1) * 5)) & 31;
    const m2 = m1 + 2;
    const cB1 = m1 * 8, eB1 = m1 * 12;
    const cB2 = m2 * 8, eB2 = m2 * 12;
    for (let i = 0; i < 8; i++) dCP[i] = MOVE_CP[cB1 + sCP[i]];
    for (let i = 0; i < 12; i++) ep0_1[i] = MOVE_EP[eB1 + sEP[i]];
    cStack1[0] = permIndex8(dCP);
    sfStack1[0] = sliceFullOf(ep0_1);

    for (let i = 0; i < 8; i++) dCP[i] = MOVE_CP[cB2 + sCP[i]];
    for (let i = 0; i < 12; i++) ep0_2[i] = MOVE_EP[eB2 + sEP[i]];
    cStack2[0] = permIndex8(dCP);
    sfStack2[0] = sliceFullOf(ep0_2);
    validCS1 = 0;
    validCS2 = 0;
  }

  function tryOneTwin(d1, lastFace, isTwin2) {
    const cap = state.bestMoves === null ? 18 : (curSVal <= 8 ? MAX_P2_DEPTH + 1 : MAX_P2_DEPTH);
    const maxD2 = Math.min(state.bestLen - 1 - curPLen - d1, cap);
    if (maxD2 < 0) return;
    const cSt = isTwin2 ? cStack2 : cStack1;
    const sfSt = isTwin2 ? sfStack2 : sfStack1;
    let v = isTwin2 ? validCS2 : validCS1;
    let c = cSt[v], sf = sfSt[v];
    for (let i = v; i < d1; i++) {
      const m = path1[i];
      c = cornerMove[c * 18 + m];
      sf = sliceFullMove[sf * 18 + m];
      cSt[i + 1] = c;
      sfSt[i + 1] = sf;
    }
    if (isTwin2) validCS2 = d1; else validCS1 = d1;
    const sp = sf - SLICE_SOLVED * 24;
    const hC = pruneCS[c * 24 + sp];
    if (hC > maxD2) return;

    let src = isTwin2 ? ep0_2 : ep0_1, dst = epBufA;
    for (let i = 0; i < 12; i++) dst[i] = src[i];
    src = epBufA; dst = epBufB;
    for (let i = 0; i < d1; i++) {
      const mBase = path1[i] * 12;
      for (let t = 0; t < 12; t++) dst[t] = src[MOVE_EP[mBase + t]];
      const tmp = src; src = dst; dst = tmp;
    }
    const edge = permIndex8(src);
    const hE = pruneES[edge * 24 + sp];
    const h2 = hC > hE ? hC : hE;
    if (h2 > maxD2) return;

    p2HitNodes = 0;
    p2HitLimit = state.bestMoves === null ? 250000 : (curSVal <= 8 ? P2_PER_HIT_CAP * 3 : P2_PER_HIT_CAP);
    p2HitAbort = false;
    for (let d2 = h2; d2 <= maxD2; d2++) {
      if (search2(c, edge, sp, 0, d2, lastFace)) {
        const map = AXIS_INV_MOVE[curViewObj.a];
        const rawLen = d1 + d2 + curPLen;
        const seq = new Array(rawLen);
        let idx = 0;
        for (let i = 0; i < d1; i++) seq[idx++] = map[path1[i]];
        for (let i = 0; i < d2; i++) seq[idx++] = map[path2[i]];
        for (let i = curPLen - 1; i >= 0; i--) {
          let pm = (curPacked >> (i * 5)) & 31;
          if (isTwin2 && i === curPLen - 1) pm += 2;
          seq[idx++] = map[pm];
        }
        const out = simplifyMoves(seq);
        if (curViewObj.inv === 1) {
          out.reverse();
          for (let i = 0; i < out.length; i++) out[i] = INV_MOVE[out[i]];
        }
        if (out.length < state.bestLen && verifySolution(state.origCube, out)) {
          state.bestLen = out.length;
          state.bestMoves = out;
          if (state.bestLen <= stopAtLen) chunkAbort = true;
        }
        return;
      }
      if (chunkAbort || taskAbort || p2HitAbort) return;
    }
  }

  function startPhase2(d1, lastFace) {
    if (state.bestLen - 1 - curPLen - d1 < 0) return;
    if (!entryReady) prepareEntry();
    tryOneTwin(d1, lastFace, false);
    if (curPLen > 0 && !chunkAbort && !taskAbort) tryOneTwin(d1, lastFace, true);
  }

  function search1(fsCls, sym, tw, depth, togo, lastFace) {
    if (togo === 0) {
      if (fsCls === GOAL_FS_CLS && tw === 0) startPhase2(depth, lastFace);
      return;
    }
    const rem = togo - 1;
    const next = rem === 0 ? NEXT1_LAST_TWIN[lastFace] : NEXT1[lastFace];
    const fBase = fsCls * 18;
    const tBase = tw * 18;
    const sBase = sym * 18;
    const nLen = next.length;
    for (let k = 0; k < nLen; k++) {
      ++curTaskUsed;
      if (++chunkNodes > chunkBudget) { chunkAbort = true; return; }
      if (curTaskUsed > curTaskCap) { taskAbort = true; return; }
      const m = next[k];
      const mp = symMove[sBase + m];
      const enc = fsMove[fBase + mp];
      const ncls = enc >> 4;
      if (pruneFS_sym[ncls] > rem) continue;
      const dsym = enc & 15;
      const ntw = twistConj[twistMove[tBase + mp] * 16 + dsym];
      if (rem === 0) {
        if (ntw === 0) {
          const mf = MOVE_FACE[m];
          path1[depth] = m;
          if (validCS1 > depth) validCS1 = depth;
          if (validCS2 > depth) validCS2 = depth;
          startPhase2(depth + 1, mf);
          if (chunkAbort || taskAbort || curPLen + depth + 1 >= state.bestLen) return;
          path1[depth] = m + 2;
          if (validCS1 > depth) validCS1 = depth;
          if (validCS2 > depth) validCS2 = depth;
          startPhase2(depth + 1, mf);
          if (chunkAbort || taskAbort || curPLen + depth + 1 >= state.bestLen) return;
        }
        continue;
      }
      const idx = ncls * 2187 + ntw;
      const nib = (pruneP1[idx >> 1] >> ((idx & 1) << 2)) & 15;
      if ((nib === 15 ? P1_UNVISITED_LB : nib) > rem) continue;
      path1[depth] = m;
      if (validCS1 > depth) validCS1 = depth;
      if (validCS2 > depth) validCS2 = depth;
      search1(ncls, symMult[dsym * 16 + sym], ntw, depth + 1, rem, MOVE_FACE[m]);
      if (chunkAbort || taskAbort || curPLen + depth + 1 >= state.bestLen) return;
    }
  }

  const MAX_H_P = [9, 9, 9, 9, P4_MAX_H, P5_MAX_H];
  while (!chunkAbort) {
    if (state.curTask === null) {
      if (state.queue.length === 0) {
        if (state.nextS >= state.bestLen) { state.done = true; break; }
        if (allowP5 && !state.hasP5 && state.nextS >= 10) extraCharge += ensureP5(state);
        enqueueS(state, state.nextS++, state.hasP5);
      }
      state.curTask = state.queue.shift();
      state.curH = 0;
      state.curIdx = 0;
      state.curTaskNodes = 0;
    }
    const task = state.curTask;
    if (task.S >= state.bestLen) { state.curTask = null; continue; }
    const p = task.p;
    const d1 = task.S - p;
    const maxH = Math.min(d1, MAX_H_P[p]);
    curPLen = p;
    curSVal = task.S;
    curTaskCap = task.cap;
    curTaskUsed = state.curTaskNodes;
    taskAbort = false;

    while (state.curH <= maxH && !chunkAbort && !taskAbort) {
      const list = state.buckets[p][state.curH];
      while (state.curIdx < list.length && !chunkAbort && !taskAbort) {
        if (task.S >= state.bestLen) { taskAbort = true; break; }
        const id = list[state.curIdx];
        curViewObj = state.views[state.entView[id]];
        curPacked = state.entMoves[id];
        entryReady = false;
        search1(state.entFS[id] >> 4, state.entFS[id] & 15, state.entTW[id], 0, d1, 6);
        if (!chunkAbort && !taskAbort) state.curIdx++;
      }
      if (!chunkAbort && !taskAbort) { state.curH++; state.curIdx = 0; }
    }
    state.curTaskNodes = curTaskUsed;
    if (!chunkAbort) state.curTask = null;
  }
  state.spent += chunkNodes;
  return chunkNodes + extraCharge;
}

function solveSet(cubes) {
  const globalBudget = cubes.length * NODES_PER_CUBE_BUDGET;
  const states = cubes.map((c) => createCubeState(c));
  let globalSpent = 0;

  // Pass 1: equal base pass (p=0..4) across all cubes; stop early on <= 15 moves.
  for (let i = 0; i < states.length; i++) {
    const budget = Math.min(PASS1_BUDGET, Math.max(0, globalBudget - globalSpent));
    globalSpent += runChunk(states[i], budget, false, 15);
  }
  // Safety guarantee: ensure every cube has a valid solution before priority refinement.
  for (let i = 0; i < states.length; i++) {
    while (states[i].bestMoves === null && !states[i].done) {
      globalSpent += runChunk(states[i], 2000000, false, 24);
    }
  }

  // Pass 2: deterministic convex-value priority rounds with lazy Twin-Leaf p=5.
  while (globalSpent < globalBudget) {
    let pick = -1;
    let bestPri = -1e9;
    for (let i = 0; i < states.length; i++) {
      const s = states[i];
      if (s.done || s.bestLen <= 14) continue;
      const base = s.bestLen >= 19 ? 20.0 : s.bestLen === 18 ? 19.4 : s.bestLen === 17 ? 18.6 : s.bestLen === 16 ? 17.0 : 14.5;
      const pri = base - s.spent / 3500000;
      if (pri > bestPri) { bestPri = pri; pick = i; }
    }
    if (pick === -1) break;
    const s = states[pick];
    const budget = Math.min(CHUNK_SIZE, globalBudget - globalSpent);
    if (budget <= 0) break;
    const used = runChunk(s, budget, s.bestLen >= 16, 14);
    globalSpent += used;
    if (used === 0) s.done = true;
  }
  return states.map((s) => s.bestMoves ?? []);
}

// ---- Driver ----
function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  buildTables();
  const ids = readdirSync(I).sort();
  const cubes = ids.map((id) => {
    const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    return cube;
  });
  const solutions = solveSet(cubes);
  for (let i = 0; i < ids.length; i++) {
    const id = ids[i];
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), solutions[i].map((m) => MOVE_NAMES[m]).join(' ') + '\n');
  }
}
if (import.meta.url === pathToFileURL(process.argv[1]).href) main();
