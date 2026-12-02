// Rubik's Cube solver: two-phase IDA* (Kociemba-style coordinates) with
// runtime-generated move and pruning tables, plus a deterministic,
// node-budgeted improvement pass that pushes solutions toward par.
// Phase 1 is pruned by three tables (twist x slice, flip x slice and
// twist x flip); the improvement pass enumerates phase-1 prefixes and
// solves each endpoint's phase 2 exactly, on both the cube and its
// inverse. Determinism: budgets are counted in search nodes only; the
// program never reads the wall clock, so two runs on the same input are
// byte-identical.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Cubie model. Conventions match the competition's cube definition exactly:
// corners URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB FR FL
// BL BR; a move is face*3+power over faces U R F D L B, power 0/1/2 =
// quarter / half / counter-quarter turn.
// ---------------------------------------------------------------------------
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

function multiplyCubes(a, b) {
  // Returns a*b: the state reached by applying b's permutation after a's, in
  // the kit's convention (result.cp[to] = a.cp[b.cp[to]], orientations add).
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const from = b.cp[to]; cp[to] = a.cp[from]; co[to] = (a.co[from] + b.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = b.ep[to]; ep[to] = a.ep[from]; eo[to] = (a.eo[from] + b.eo[to]) % 2; }
  return { cp, co, ep, eo };
}

const IDENTITY = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
// MOVES[m]: cubie cube for move m (face*3+power), i.e. BASIC face applied
// power+1 times.
const MOVES = [];
for (let f = 0; f < 6; f++) {
  let cur = IDENTITY;
  for (let p = 0; p < 3; p++) { cur = multiplyCubes(cur, BASIC[f]); MOVES.push(cur); }
}

function applyMoveInPlace(cube, m) {
  const M = MOVES[m];
  const cp = cube.cp, co = cube.co, ep = cube.ep, eo = cube.eo;
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let to = 0; to < 8; to++) { const from = M.cp[to]; ncp[to] = cp[from]; nco[to] = (co[from] + M.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const from = M.ep[to]; nep[to] = ep[from]; neo[to] = (eo[from] + M.eo[to]) % 2; }
  cube.cp = ncp; cube.co = nco; cube.ep = nep; cube.eo = neo;
}

// ---------------------------------------------------------------------------
// Facelet parsing (Kociemba order U R F D L B, nine facelets per face).
// ---------------------------------------------------------------------------
const FACES = 'URFDLB';
const fc = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fc('U', 9), fc('R', 1), fc('F', 3)], [fc('U', 7), fc('F', 1), fc('L', 3)],
  [fc('U', 1), fc('L', 1), fc('B', 3)], [fc('U', 3), fc('B', 1), fc('R', 3)],
  [fc('D', 3), fc('F', 9), fc('R', 7)], [fc('D', 1), fc('L', 9), fc('F', 7)],
  [fc('D', 7), fc('B', 9), fc('L', 7)], [fc('D', 9), fc('R', 9), fc('B', 7)],
];
const EDGE_FACELET = [
  [fc('U', 6), fc('R', 2)], [fc('U', 8), fc('F', 2)], [fc('U', 4), fc('L', 2)], [fc('U', 2), fc('B', 2)],
  [fc('D', 6), fc('R', 8)], [fc('D', 2), fc('F', 8)], [fc('D', 4), fc('L', 8)], [fc('D', 8), fc('B', 8)],
  [fc('F', 6), fc('R', 4)], [fc('F', 4), fc('L', 6)], [fc('B', 6), fc('L', 4)], [fc('B', 4), fc('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function parseFacelets(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const letters = [s[CORNER_FACELET[i][0]], s[CORNER_FACELET[i][1]], s[CORNER_FACELET[i][2]]];
    let ori = 0;
    for (let n = 0; n < 3; n++) if (letters[n] === 'U' || letters[n] === 'D') { ori = n; break; }
    co[i] = ori;
    const name = letters[ori % 3] + letters[(ori + 1) % 3] + letters[(ori + 2) % 3];
    cp[i] = CORNER_COLOR.indexOf(name);
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    const cubie = EDGE_COLOR.indexOf(a + b) >= 0 ? EDGE_COLOR.indexOf(a + b) : EDGE_COLOR.indexOf(b + a);
    const primary = EDGE_COLOR[cubie][0]; // U/D colour for UD edges, F/B for slice edges
    eo[i] = a === primary ? 0 : 1;
    ep[i] = cubie;
  }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------------------
// Coordinates.
// ---------------------------------------------------------------------------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function cnk(n, k) { if (k < 0 || k > n || n < 0) return 0; let r = 1; for (let i = 0; i < k; i++) r = r * (n - i) / (i + 1); return r; }

function twistCoord(co) { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + co[i]; return v; }
function flipCoord(eo) { let v = 0; for (let i = 0; i < 11; i++) v = v * 2 + eo[i]; return v; }
// Colex ranking of the four slice-edge positions (edges 8..11).
function sliceCoord(ep) {
  let v = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { v += cnk(i, k + 1); k++; }
  return v;
}
const SLICE_GOAL = 494; // positions {8,9,10,11}
function permCoord(p) {
  let v = 0;
  for (let i = 0; i < p.length; i++) { let c = 0; for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) c++; v += c * FACT[p.length - 1 - i]; }
  return v;
}
function slicePermCoord(ep) { return permCoord([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]); }

function decodeTwist(v) {
  const co = new Array(8); let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = v % 3; sum += co[i]; v = (v / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function decodeFlip(v) {
  const eo = new Array(12); let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = v % 2; sum += eo[i]; v = (v / 2) | 0; }
  eo[11] = sum % 2;
  return eo;
}
function decodeSlicePositions(idx) {
  const pos = [0, 0, 0, 0]; let a = idx;
  for (let k = 3; k >= 0; k--) {
    let p = k;
    const maxP = k === 3 ? 11 : pos[k + 1] - 1;
    while (p < maxP && cnk(p + 1, k + 1) <= a) p++;
    pos[k] = p; a -= cnk(p, k + 1);
  }
  return pos;
}
function decodePerm(v, n) {
  const rest = []; for (let i = 0; i < n; i++) rest.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const idx = (v / f) | 0; v -= idx * f; p[i] = rest.splice(idx, 1)[0]; }
  return p;
}

// ---------------------------------------------------------------------------
// Move tables, generated at runtime from the cubie model.
// ---------------------------------------------------------------------------
function buildMoveTables() {
  const twistMove = new Int32Array(2187 * 18);
  for (let v = 0; v < 2187; v++) {
    const cube = { cp: IDENTITY.cp.slice(), co: decodeTwist(v), ep: IDENTITY.ep.slice(), eo: IDENTITY.eo.slice() };
    for (let m = 0; m < 18; m++) { const c = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() }; applyMoveInPlace(c, m); twistMove[v * 18 + m] = twistCoord(c.co); }
  }
  const flipMove = new Int32Array(2048 * 18);
  for (let v = 0; v < 2048; v++) {
    const cube = { cp: IDENTITY.cp.slice(), co: IDENTITY.co.slice(), ep: IDENTITY.ep.slice(), eo: decodeFlip(v) };
    for (let m = 0; m < 18; m++) { const c = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() }; applyMoveInPlace(c, m); flipMove[v * 18 + m] = flipCoord(c.eo); }
  }
  const sliceMove = new Int32Array(495 * 18);
  for (let v = 0; v < 495; v++) {
    const pos = decodeSlicePositions(v);
    const ep = new Array(12); let others = [0, 1, 2, 3, 4, 5, 6, 7];
    for (let i = 0; i < 12; i++) ep[i] = -1;
    pos.forEach((p, k) => { ep[p] = 8 + k; });
    for (let i = 0; i < 12; i++) if (ep[i] < 0) ep[i] = others.shift();
    const cube = { cp: IDENTITY.cp.slice(), co: IDENTITY.co.slice(), ep, eo: IDENTITY.eo.slice() };
    for (let m = 0; m < 18; m++) { const c = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() }; applyMoveInPlace(c, m); sliceMove[v * 18 + m] = sliceCoord(c.ep); }
  }
  const cornerMove = new Int32Array(40320 * 18);
  for (let v = 0; v < 40320; v++) {
    const cube = { cp: decodePerm(v, 8), co: IDENTITY.co.slice(), ep: IDENTITY.ep.slice(), eo: IDENTITY.eo.slice() };
    for (let m = 0; m < 18; m++) { const c = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() }; applyMoveInPlace(c, m); cornerMove[v * 18 + m] = permCoord(c.cp); }
  }
  const udEdgeMove = new Int32Array(40320 * 18);
  for (let v = 0; v < 40320; v++) {
    const ep = decodePerm(v, 8).concat([8, 9, 10, 11]);
    const cube = { cp: IDENTITY.cp.slice(), co: IDENTITY.co.slice(), ep, eo: IDENTITY.eo.slice() };
    for (let m = 0; m < 18; m++) { const c = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() }; applyMoveInPlace(c, m); udEdgeMove[v * 18 + m] = permCoord(c.ep.slice(0, 8)); }
  }
  const slicePermMove = new Int32Array(24 * 18);
  for (let v = 0; v < 24; v++) {
    const ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(decodePerm(v, 4).map(x => x + 8));
    const cube = { cp: IDENTITY.cp.slice(), co: IDENTITY.co.slice(), ep, eo: IDENTITY.eo.slice() };
    for (let m = 0; m < 18; m++) { const c = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() }; applyMoveInPlace(c, m); slicePermMove[v * 18 + m] = slicePermCoord(c.ep); }
  }
  return { twistMove, flipMove, sliceMove, cornerMove, udEdgeMove, slicePermMove };
}

// ---------------------------------------------------------------------------
// Pruning tables by breadth-first search from the goal.
// ---------------------------------------------------------------------------
function buildPruning(sizeA, sizeB, moveA, moveB, goalA, goalB, moves) {
  const size = sizeA * sizeB;
  const dist = new Int8Array(size).fill(-1);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  const start = goalA * sizeB + goalB;
  dist[start] = 0; queue[tail++] = start;
  while (head < tail) {
    const cur = queue[head++];
    const a = (cur / sizeB) | 0, b = cur % sizeB;
    const d = dist[cur] + 1;
    for (const m of moves) {
      const na = moveA[a * 18 + m], nb = moveB[b * 18 + m];
      const nidx = na * sizeB + nb;
      if (dist[nidx] === -1) { dist[nidx] = d; queue[tail++] = nidx; }
    }
  }
  return dist;
}

const ALL_MOVES = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const PHASE2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U,D any; R,F,L,B half only
// Candidate moves after a given previous face (index prevFace+1; 0 = none),
// with the search's skip rule baked in: on the same axis as the previous
// face only the higher-numbered face may follow. Traversal order and node
// counting are exactly as in a per-move skip test; this just hoists the
// arithmetic out of the hot loops.
function movesAfter(moves) {
  const out = [moves];
  for (let pf = 0; pf < 6; pf++) out.push(moves.filter(m => { const f = (m / 3) | 0; return !(f % 3 === pf % 3 && f <= pf); }));
  return out;
}
const ALL_AFTER = movesAfter(ALL_MOVES);
const P2_AFTER = movesAfter(PHASE2_MOVES);

let T = null; // tables, built once
function buildTables() {
  const mv = buildMoveTables();
  const prunTS = buildPruning(2187, 495, mv.twistMove, mv.sliceMove, 0, SLICE_GOAL, ALL_MOVES);
  const prunFS = buildPruning(2048, 495, mv.flipMove, mv.sliceMove, 0, SLICE_GOAL, ALL_MOVES);
  // Twist x flip: pairs the two orientation coordinates, which the two
  // slice tables each see only separately. Measured on 50 random cubes it
  // prunes phase 1 hard enough to reach one phase-1 layer deeper at the
  // same node budget (and cracked cubes the slice tables alone could not).
  const prunTF = buildPruning(2187, 2048, mv.twistMove, mv.flipMove, 0, 0, ALL_MOVES);
  const prunCS = buildPruning(40320, 24, mv.cornerMove, mv.slicePermMove, 0, 0, PHASE2_MOVES);
  const prunES = buildPruning(40320, 24, mv.udEdgeMove, mv.slicePermMove, 0, 0, PHASE2_MOVES);
  T = { ...mv, prunTS, prunFS, prunTF, prunCS, prunES };
}

// ---------------------------------------------------------------------------
// Search. A shared node counter enforces fixed work budgets (determinism).
// ---------------------------------------------------------------------------
const search = { nodes: 0, budget: 0, aborted: false };

function phase2DFS(cp, uep, sp, depth, prevFace, path) {
  if (search.aborted) return false;
  const est = Math.max(T.prunCS[cp * 24 + sp], T.prunES[uep * 24 + sp]);
  if (est > depth) return false;
  if (est === 0) return true;
  if (depth === 0) return false;
  const cRow = cp * 18, eRow = uep * 18, sRow = sp * 18;
  for (const m of P2_AFTER[prevFace + 1]) {
    if (++search.nodes > search.budget) { search.aborted = true; return false; }
    path.push(m);
    if (phase2DFS(T.cornerMove[cRow + m], T.udEdgeMove[eRow + m], T.slicePermMove[sRow + m], depth - 1, (m / 3) | 0, path)) return true;
    path.pop();
    if (search.aborted) return false;
  }
  return false;
}

// Try to complete the current phase-1 path within `rem` further moves.
function tryPhase2(cube, path, rem, out) {
  const c = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
  for (const m of path) applyMoveInPlace(c, m);
  const cp = permCoord(c.cp), uep = permCoord(c.ep.slice(0, 8)), sp = slicePermCoord(c.ep);
  const est = Math.max(T.prunCS[cp * 24 + sp], T.prunES[uep * 24 + sp]);
  if (est > rem) return false;
  const path2 = [];
  for (let d2 = est; d2 <= rem; d2++) {
    path2.length = 0;
    if (phase2DFS(cp, uep, sp, d2, path.length ? ((path[path.length - 1] / 3) | 0) : -1, path2)) {
      out.push(...path, ...path2);
      return true;
    }
    if (search.aborted) return false;
  }
  return false;
}

function phase1DFS(cube, tw, fl, sl, depthLeft, totalRem, prevFace, path, out) {
  if (search.aborted) return false;
  const est = Math.max(T.prunTS[tw * 495 + sl], T.prunFS[fl * 495 + sl], T.prunTF[tw * 2048 + fl]);
  if (est > depthLeft) return false;
  if (est === 0) return tryPhase2(cube, path, totalRem, out);
  if (depthLeft === 0) return false;
  const tRow = tw * 18, fRow = fl * 18, sRow = sl * 18;
  for (const m of ALL_AFTER[prevFace + 1]) {
    if (++search.nodes > search.budget) { search.aborted = true; return false; }
    path.push(m);
    if (phase1DFS(cube, T.twistMove[tRow + m], T.flipMove[fRow + m], T.sliceMove[sRow + m], depthLeft - 1, totalRem - 1, (m / 3) | 0, path, out)) return true;
    path.pop();
    if (search.aborted) return false;
  }
  return false;
}

// Find a solution of length <= maxLen within the node budget; returns the
// move list or null. Sets search.aborted when the budget ran out. Phase-1
// depth is iterated explicitly (the classic two-phase structure): without
// that, a depth-first dive spends the whole budget inside phase 1 alone.
function searchTotal(cube, maxLen, budget) {
  search.nodes = 0; search.budget = budget; search.aborted = false;
  const tw = twistCoord(cube.co), fl = flipCoord(cube.eo), sl = sliceCoord(cube.ep);
  const est1 = Math.max(T.prunTS[tw * 495 + sl], T.prunFS[fl * 495 + sl], T.prunTF[tw * 2048 + fl]);
  const out = [];
  for (let d1 = est1; d1 <= Math.min(maxLen, 16); d1++) {
    out.length = 0;
    if (phase1DFS(cube, tw, fl, sl, d1, maxLen, -1, [], out)) return out;
    if (search.aborted) return null;
  }
  return null;
}

// Shortest phase-2 completion of an endpoint, with length <= limit, or null.
// IDA from the pruning estimate upward, so the first hit is exact for this
// endpoint.
function phase2Exact(cp, uep, sp, limit, prevFace) {
  const est = Math.max(T.prunCS[cp * 24 + sp], T.prunES[uep * 24 + sp]);
  if (est > limit) return null;
  const path2 = [];
  for (let d2 = est; d2 <= limit; d2++) {
    path2.length = 0;
    if (phase2DFS(cp, uep, sp, d2, prevFace, path2)) return path2.slice();
    if (search.aborted) return null;
  }
  return null;
}

// Optimal-two-phase improvement: enumerate phase-1 prefixes by increasing
// depth, solve each endpoint's phase 2 exactly, and keep the best total.
// Any endpoint that cannot beat the incumbent (prefix + estimate >= best)
// is skipped, so the same node budget reaches much shorter solutions than
// re-running a fixed-target search for every length.
let optBest = null, optBestLen = 0;

function endpoint(cube, path) {
  const c = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
  for (const m of path) applyMoveInPlace(c, m);
  const cp = permCoord(c.cp), uep = permCoord(c.ep.slice(0, 8)), sp = slicePermCoord(c.ep);
  const est = Math.max(T.prunCS[cp * 24 + sp], T.prunES[uep * 24 + sp]);
  if (path.length + est >= optBestLen) return;
  const prevFace = path.length ? ((path[path.length - 1] / 3) | 0) : -1;
  const p2 = phase2Exact(cp, uep, sp, optBestLen - path.length - 1, prevFace);
  if (p2) { optBest = path.concat(p2); optBestLen = optBest.length; }
}

function phase1Enum(cube, tw, fl, sl, depthLeft, prevFace, path) {
  if (search.aborted) return;
  const est = Math.max(T.prunTS[tw * 495 + sl], T.prunFS[fl * 495 + sl], T.prunTF[tw * 2048 + fl]);
  if (est > depthLeft) return;
  if (depthLeft === 0) { if (est === 0) endpoint(cube, path); return; }
  const tRow = tw * 18, fRow = fl * 18, sRow = sl * 18;
  for (const m of ALL_AFTER[prevFace + 1]) {
    if (++search.nodes > search.budget) { search.aborted = true; return; }
    path.push(m);
    phase1Enum(cube, T.twistMove[tRow + m], T.flipMove[fRow + m], T.sliceMove[sRow + m], depthLeft - 1, (m / 3) | 0, path);
    path.pop();
    if (search.aborted) return;
  }
}

function improve(cube, budget, startBest, capLen) {
  optBest = startBest; optBestLen = startBest ? startBest.length : capLen;
  search.nodes = 0; search.budget = budget; search.aborted = false;
  const tw = twistCoord(cube.co), fl = flipCoord(cube.eo), sl = sliceCoord(cube.ep);
  const est1 = Math.max(T.prunTS[tw * 495 + sl], T.prunFS[fl * 495 + sl], T.prunTF[tw * 2048 + fl]);
  for (let d1 = est1; d1 <= 16 && d1 < optBestLen; d1++) {
    phase1Enum(cube, tw, fl, sl, d1, -1, []);
    if (search.aborted) break;
  }
  return optBest;
}

// ---------------------------------------------------------------------------
// Search variants: the same tables serve the cube and its inverse. The
// inverse decomposes differently, so the best total over the two views is
// usually shorter than either alone. (Axis-rotated colour-relabelling
// views were also tried: across 50 measured cubes at three budget levels
// they never once produced the winning solution, so their nodes are spent
// on the two productive views instead.) Every candidate is verified
// against the original cube before it is accepted, so a variant can never
// corrupt the answer.
// ---------------------------------------------------------------------------
function isSolvedCube(cube) {
  for (let i = 0; i < 8; i++) if (cube.cp[i] !== i || cube.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (cube.ep[i] !== i || cube.eo[i] !== 0) return false;
  return true;
}

function verifies(cube, moves) {
  const c = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
  for (const m of moves) applyMoveInPlace(c, m);
  return isSolvedCube(c);
}

function invertCube(cube) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[cube.cp[i]] = i; co[cube.cp[i]] = (3 - cube.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[cube.ep[i]] = i; eo[cube.ep[i]] = cube.eo[i]; }
  return { cp, co, ep, eo };
}

const INV_POWER = [2, 1, 0];
function invertSolution(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) { const m = moves[i]; out.push(((m / 3) | 0) * 3 + INV_POWER[m % 3]); }
  return out;
}

const QUICK_BUDGET = 1500000;
const IMPROVE_NODES = 22000000;
const VARIANT_NODES = 9000000;

function solveCube(cube, facelets) {
  let best = searchTotal(cube, 22, QUICK_BUDGET);
  if (!best) best = searchTotal(cube, 24, QUICK_BUDGET * 2);
  if (!best) best = searchTotal(cube, 28, QUICK_BUDGET * 4);
  if (!best) return [];
  best = improve(cube, IMPROVE_NODES, best, best.length);

  // Inverse view: solve the inverse cube, invert the solution back.
  const inv = invertCube(cube);
  const invBest = improve(inv, VARIANT_NODES, null, best.length);
  if (invBest) {
    const mapped = invertSolution(invBest);
    if (mapped.length < best.length && verifies(cube, mapped)) best = mapped;
  }
  return best;
}

// ---------------------------------------------------------------------------
// Main: answer every instance in the input directory.
// ---------------------------------------------------------------------------
const MOVE_NAME = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVE_NAME.push(FACES[f] + (p === 1 ? '2' : p === 2 ? "'" : ''));

function main() {
  buildTables();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    const raw = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    const cube = parseFacelets(raw);
    const sol = solveCube(cube, raw);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), sol.map(m => MOVE_NAME[m]).join(' ') + '\n');
  }
}

main();
