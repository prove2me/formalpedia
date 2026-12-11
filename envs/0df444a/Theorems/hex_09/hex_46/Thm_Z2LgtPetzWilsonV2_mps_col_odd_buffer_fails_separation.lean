-- Prove2me | Theorems.hex_09.hex_46.Thm_Z2LgtPetzWilsonV2_mps_col_odd_buffer_fails_separation
-- name    : Z2LgtPetzWilsonV2.mps_col_odd_buffer_fails_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:20:22.189773+00:00
-- url     : https://prove2.me/theorems/0946695b-7b3e-5660-85b2-186f4bdd4a96
-- title:
--   Mps col odd buffer fails separation: T11: Contiguous 1D Column-Major MPS Buffer Failure at EVERY Odd |B| = 2*w - 1
-- statement:
--   T11: Contiguous 1D Column-Major MPS Buffer Failure at EVERY Odd |B| = 2*w - 1.
--       For every Lx >= 4 and every w >= 1 with w + 1 <= Lx, with A = {idx < 2} and
--       contiguous buffer B_MPS = {2 <= idx < 2 + (2*w - 1)} = {2..2*w}, the plaquette
--       (w - 1, 1) (index 2*w - 1, in A when w = 1 or in the (w-1)-th column when w >= 2)
--       and (w, 1) (index 2*w + 1 in C) are DIRECTLY ADJACENT by a horizontal edge,
--       bypassing the w-th column (leaving zero barrier at w = 1 and depth w - 1 for w >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtPetzWilsonV2.mps_col_odd_buffer_fails_separation` from `src/lean/Z2LgtPetzWilsonV2.lean` (`ARR-2026-29YZ0PQA699GV8T9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Petz Recoverability Versus Wilson-Loop Diagnostics in (2+1)D Z2 Lattice Gauge Theory: Exact Closed-Loop Duality, Geometric Collars Versus MPS Flux Cuts, and Ani", AIRR.SCIENCE record ARR-2026-29YZ0PQA699GV8T9, https://airr.science/papers/ARR-2026-29YZ0PQA699GV8T9/ — src/lean/Z2LgtPetzWilsonV2.lean#L241-L252

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem Z2LgtPetzWilsonV2.mps_col_odd_buffer_fails_separation (Lx w : Nat) (hw1 : 1 ≤ w) (hw2 : w + 1 ≤ Lx) :
    let u : Nat × Nat := (w - 1, 1)
    let c : Nat × Nat := (w, 1)
    mpsColIndex u < 2 * w ∧ 2 * w + 1 ≤ mpsColIndex c ∧ ladderAdj Lx u c := by sorry
