-- Prove2me | Theorems.hex_39.hex_3f.Thm_Airr_8F3AVS_NonlinearChoiWeyl_indefinite_schur_n3_witness
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.indefinite_schur_n3_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:34:08.355517+00:00
-- url     : https://prove2.me/theorems/393f132a-6de9-59cb-98f1-c289edf15359
-- title:
--   Indefinite schur n3 witness: Exact 3x3 scaled Schur multiplier `M = [[4,-3,-3],[-3,4,-3],[-3,-3,4]]`:
-- statement:
--   Exact 3x3 scaled Schur multiplier `M = [[4,-3,-3],[-3,4,-3],[-3,-3,4]]`:
--       (1) `M` is strictly indefinite (`1^T M 1 = -6 < 0`), yet
--       (2) every 2x2 principal quadratic form `4 x^2 - 6 x y + 4 y^2` is strictly PSD
--           (via sum-of-squares `4 * (4 x^2 - 6 x y + 4 y^2) = (4x - 3y)^2 + 7 y^2 >= 0`),
--       proving that `Phi_M(X) = M o ((Tr X) X - X^2)` is NL-CP despite `M` being indefinite!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.indefinite_schur_n3_witness` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L613-L628

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.indefinite_schur_n3_witness :
    (4 + (-3) + (-3) + (-3) + 4 + (-3) + (-3) + (-3) + 4 : Int) = -6 ∧
    ∀ x y : Int, 4 * (4 * x * x - 6 * x * y + 4 * y * y) =
      (4 * x - 3 * y) * (4 * x - 3 * y) + 7 * (y * y) ∧
      4 * x * x - 6 * x * y + 4 * y * y ≥ 0 := by sorry
