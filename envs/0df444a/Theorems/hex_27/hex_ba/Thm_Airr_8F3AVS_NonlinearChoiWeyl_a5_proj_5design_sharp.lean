-- Prove2me | Theorems.hex_27.hex_ba.Thm_Airr_8F3AVS_NonlinearChoiWeyl_a5_proj_5design_sharp
-- name    : Airr_8F3AVS.NonlinearChoiWeyl.a5_proj_5design_sharp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:33:27.499619+00:00
-- url     : https://prove2.me/theorems/27ba7c81-59cc-5bb7-99b2-748c1d4d8007
-- title:
--   A5 proj 5design sharp (ARR-2026-5B0SSE6BHG8F3AVS)
-- statement:
--   Formalized theorem `Airr_8F3AVS.NonlinearChoiWeyl.a5_proj_5design_sharp` from **Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold** (`ARR-2026-5B0SSE6BHG8F3AVS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NonlinearChoiWeyl.lean` (`ARR-2026-5B0SSE6BHG8F3AVS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean#L516-L523

import Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS

open Airr_8F3AVS.NonlinearChoiWeyl Airr_8F3AVS.NonlinearChoiWeyl.GInt Airr_8F3AVS.NonlinearChoiWeyl.Q4 Airr_8F3AVS.NonlinearChoiWeyl.ZPhi Airr_8F3AVS.NonlinearChoiWeyl.EInt Airr_8F3AVS NonlinearChoiWeyl GInt ZPhi EInt

theorem Airr_8F3AVS.NonlinearChoiWeyl.a5_proj_5design_sharp :
    a5CharSum 0 = ZPhi.ofInt 60 ∧
    a5CharSum 1 = ZPhi.ofInt 0 ∧
    a5CharSum 2 = ZPhi.ofInt 0 ∧
    a5CharSum 3 = ZPhi.ofInt 0 ∧
    a5CharSum 4 = ZPhi.ofInt 0 ∧
    a5CharSum 5 = ZPhi.ofInt 0 ∧
    a5CharSum 6 = ZPhi.ofInt 60 := by sorry
