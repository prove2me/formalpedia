-- Prove2me | Theorems.hex_2c.hex_61.Thm_DeGiorgi_superExactShiftReg_deriv_abs_le_inv_rpow_of_pos
-- name    : DeGiorgi.superExactShiftReg_deriv_abs_le_inv_rpow_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:12:16.872164+00:00
-- url     : https://prove2.me/theorems/2c618927-99f7-50c1-a9ff-387812c8c1fa
-- title:
--   De Giorgi: super Exact Shift Reg deriv abs le inv rpow of pos
-- statement:
--   The De Giorgi construction uses the super Exact Shift Reg deriv abs le inv rpow of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L153-L176
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L153-L176

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000

theorem DeGiorgi.superExactShiftReg_deriv_abs_le_inv_rpow_of_pos
    {ε q t : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) (ht : 0 < t) :
    |deriv (superExactShiftReg ε (-q)) t| ≤ q * |t⁻¹| ^ (q + 1) := by sorry
