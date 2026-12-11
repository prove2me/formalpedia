-- Prove2me | Theorems.hex_30.hex_95.Thm_Airr_8F3AVS_NonlinearChoiWeyl_pieri_adjoint_n3
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.pieri_adjoint_n3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:31:07.840813+00:00
-- url     : https://prove2.me/theorems/3095e91c-d64f-5fc1-a5c5-10fe8f412a80
-- title:
--   Pieri adjoint n3: Exact Pieri polynomial identity for `n = 3`:
-- statement:
--   Exact Pieri polynomial identity for `n = 3`:
--       `e_1 * e_2 - e_3 = s_{(2,1)}` (8 monomials, weight-1 multiplicity 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.pieri_adjoint_n3` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L188-L193

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.pieri_adjoint_n3 (x y z : Int) :
    (x + y + z) * (x * y + x * z + y * z) - x * y * z =
      x ^ 2 * y + x * y ^ 2 + x ^ 2 * z + x * z ^ 2 + y ^ 2 * z + y * z ^ 2 + 2 * x * y * z := by sorry
