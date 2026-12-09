-- Prove2me | Theorems.hex_2d.hex_cf.Thm_DistanceThreeEigSwitching_mul_ge_two_sub_two
-- name    : DistanceThreeEigSwitching.mul_ge_two_sub_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:22:19.245952+00:00
-- url     : https://prove2.me/theorems/2dcfdc74-f7d1-59be-a5d9-3eec0839235b
-- title:
--   Mul ge two sub two: Helper algebraic inequality: for `p ≥ 2` and `t - p ≥ 2`, `p * (t - p) ≥ 2 * (t - 2)`
-- statement:
--   Helper algebraic inequality: for `p ≥ 2` and `t - p ≥ 2`, `p * (t - p) ≥ 2 * (t - 2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceThreeEigSwitching.mul_ge_two_sub_two` from `src/lean/DistanceThreeEigSwitchingCore.lean` (`ARR-2026-50GYXTNMTH87HTDY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cartesian Ratio-Matching Closure, Kernel-Projection Obstructions, and E_r-Equitable Complex Seidel-Switching Families for Distance Spectrum {rho, 0, -c}", AIRR.SCIENCE record ARR-2026-50GYXTNMTH87HTDY, https://airr.science/papers/ARR-2026-50GYXTNMTH87HTDY/ â€” src/lean/DistanceThreeEigSwitchingCore.lean#L145-L158

import Definitions.hex_76.hex_0b.Def_DistanceThreeEigSwitchingCore_87HTDY

open DistanceThreeEigSwitching

theorem DistanceThreeEigSwitching.mul_ge_two_sub_two (t p : Nat) (hp : p ≥ 2) (hsub : t - p ≥ 2) :
    p * (t - p) ≥ 2 * (t - 2) := by sorry
