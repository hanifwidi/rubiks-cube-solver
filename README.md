# Rubik's Cube Solver — make.fun bounty

[![make.fun bounty](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/hanifwidi/rubiks-cube-solver/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/hanifwidi/rubiks-cube-solver/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

A from-scratch implementation of Herbert Kociemba's two-phase algorithm in a
single dependency-free `main.ts` (Node 22, pure JavaScript). It reads
`/input/<id>/cube.txt` (54-letter Kociemba facelet string) and writes
`/output/<id>/solution.txt` (moves in the half-turn metric, whitespace
separated) for all 10 cubes of a set, inside the 60-second wall budget.

## How it works

- **Cubie model** (`cp/co/ep/eo`) with the six face turns; the input facelet
  string is parsed into cubie form (round-trip verified).
- **Coordinates**: corner twist (2187), edge flip (2048), UD-slice positions
  (495), corner permutation (40320), UD-edge permutation (40320), slice
  permutation (24). All move tables are built at startup from the cubie model.
- **Pruning tables** (BFS, built at startup, ~2 s): (twist,flip),
  (twist,slice), (flip,slice) for phase 1; (corner,slice) and edge depth for
  phase 2. Every entry is a lower bound, so their max is an admissible
  heuristic.
- **Search**: IDA* phase 1 into subgroup G1, then IDA* phase 2 (U/D quarter
  turns, R/L/F/B half turns only). Phase-1 depth is raised one step at a
  time so short phase-1 prefixes are tried first. Solutions are searched
  shortest-first: secure any solution of at most 22 moves, then try 21, 20,
  19, 18 with the remaining budget.
- **Deterministic**: every search is bounded by fixed node counts, never by
  the clock — two executions write byte-identical outputs (verified).

## Practice-set results (kit's `grade-local`, `--driver process`)

| | Score | Solution lengths |
|---|---|---|
| House baseline (two-phase 1.0.0) | 585,405 | 20, 21, 22 ×8 |
| **This solver** | **636,474** | 18, 19 ×2, 20 ×3, 21 ×3, 22 |

`passed: 1`, `answered: 10/10`, L1 regrade reproduced byte for byte.
Executions 12.5 s / 20.5 s of the 60 s wall budget (second run slower under
parallel load on the build machine; work is node-capped, so it cannot run
away). Size: 19,935 bytes, 1 file — far under the 1 MiB repository limit.

See `BUILD-NOTES.md` for the full story, including the two bugs found while
testing (pruning-table start index, edge-table composition) and the exact
submit steps.
