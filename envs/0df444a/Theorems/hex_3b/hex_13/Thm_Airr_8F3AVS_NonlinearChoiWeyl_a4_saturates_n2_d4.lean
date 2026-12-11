-- Prove2me | Theorems.hex_3b.hex_13.Thm_Airr_8F3AVS_NonlinearChoiWeyl_a4_saturates_n2_d4
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.a4_saturates_n2_d4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:32:58.729113+00:00
-- url     : https://prove2.me/theorems/3b13f848-bc01-5026-bce6-4bbba2bcd8c8
-- title:
--   A4 saturates n2 d4: Exact `A4` saturation of `Phi_{(2), 0} = s_{(2)}^2 - det^2` at `k = 12` (Theorem 5.1):
-- statement:
--   Exact `A4` saturation of `Phi_{(2), 0} = s_{(2)}^2 - det^2` at `k = 12` (Theorem 5.1):
--       `sum_{g in A4} s_{(2)}(g)^2 = 12 = sum_{g in A4} det(g)^2`, proving `c_*(12) = 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8F3AVS.NonlinearChoiWeyl.a4_saturates_n2_d4` from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L439-L442

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.a4_saturates_n2_d4 :
    A4_list.foldl (fun acc q => acc + (a4_s2 q) * (a4_s2 q)) 0 = 12 := by sorry
