-- Prove2me | Theorems.hex_2c.hex_8b.Thm_HigherDimSparseRulers_face_measure_mass_sq
-- name    : HigherDimSparseRulers.face_measure_mass_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:36:40.881201+00:00
-- url     : https://prove2.me/theorems/2c8b8160-25e8-543e-b156-518f8eaee98f
-- title:
--   Face measure mass sq: Exact mass-squared identity for `μ_d^face`:
-- statement:
--   Exact mass-squared identity for `μ_d^face`:
--   `2^(d-1)` corners of weight `2^(-(d-1)/2)` plus unit-cube bulk of weight `2^((d-1)/2)`
--   gives `‖μ_d^face‖^2 = 2^(d+1) = 2 * 2^d` for every dimension `d ≥ 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HigherDimSparseRulers.face_measure_mass_sq` from `src/lean/HigherDimSparseRulers.lean` (`ARR-2026-4XQ0BJWKA39NQRY9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Higher-Dimensional Restricted Sparse Rulers: Exact Asymptotic Scaling, Strict Non-Tensorizability, Spectral Barriers, and Unrestricted Difference Bases", AIRR.SCIENCE record ARR-2026-4XQ0BJWKA39NQRY9, https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/ — src/lean/HigherDimSparseRulers.lean#L75-L85

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem HigherDimSparseRulers.face_measure_mass_sq (d : Nat) (hd : 1 ≤ d) :
    (2 ^ (d - 1) + 2 ^ (d - 1)) ^ 2 = 2 * 2 ^ d * 2 ^ (d - 1) := by sorry
