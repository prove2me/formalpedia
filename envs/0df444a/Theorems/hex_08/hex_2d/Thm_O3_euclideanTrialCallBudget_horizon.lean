-- Prove2me | Theorems.hex_08.hex_2d.Thm_O3_euclideanTrialCallBudget_horizon
-- name    : O3.euclideanTrialCallBudget_horizon
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:38:32.134391+00:00
-- url     : https://prove2.me/theorems/082deaa4-7244-5200-94a6-0e0cae5d2b42
-- title:
--   O3: euclidean Trial Call Budget horizon
-- statement:
--   Universal concrete call constant for the diagonal Euclidean horizon.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L146-L155
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L146-L155

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
set_option autoImplicit true
open O3

theorem O3.euclideanTrialCallBudget_horizon {kappa : ℝ} (hkappa : 1 ≤ kappa) :
    (euclideanTrialCallBudget (euclideanHorizon kappa)
      (euclideanHorizon kappa) : ℝ) ≤ 10 * Real.sqrt kappa := by sorry
