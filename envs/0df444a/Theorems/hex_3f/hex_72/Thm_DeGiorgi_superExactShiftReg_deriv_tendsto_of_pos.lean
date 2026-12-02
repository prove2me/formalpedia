-- Prove2me | Theorems.hex_3f.hex_72.Thm_DeGiorgi_superExactShiftReg_deriv_tendsto_of_pos
-- name    : DeGiorgi.superExactShiftReg_deriv_tendsto_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:11:27.727925+00:00
-- url     : https://prove2.me/theorems/3f7243d5-8778-56fd-a4e4-eb139fdfdae2
-- title:
--   De Giorgi: super Exact Shift Reg deriv tendsto of pos
-- statement:
--   The De Giorgi construction uses the super Exact Shift Reg deriv tendsto of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L70-L93
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L70-L93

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

theorem DeGiorgi.superExactShiftReg_deriv_tendsto_of_pos
    {a t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun n : ℕ => deriv (superExactShiftReg (superEpsSeq n) a) t)
      Filter.atTop (nhds (a * t ^ (a - 1))) := by sorry
