-- Prove2me | Theorems.hex_05.hex_cb.Thm_DeGiorgi_superExactPowerCutoff_tendsto_powerCutoff_of_pos
-- name    : DeGiorgi.superExactPowerCutoff_tendsto_powerCutoff_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:11:47.96548+00:00
-- url     : https://prove2.me/theorems/05cb20f1-2071-56b4-9d71-a37a44150a82
-- title:
--   De Giorgi: super Exact Power Cutoff tendsto power Cutoff of pos
-- statement:
--   The De Giorgi construction uses the super Exact Power Cutoff tendsto power Cutoff of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L96-L112
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L96-L112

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
omit [NeZero d]

theorem DeGiorgi.superExactPowerCutoff_tendsto_powerCutoff_of_pos
    {u η : E → ℝ} {p : ℝ} {x : E}
    (hux : 0 < u x) :
    Filter.Tendsto (fun n : ℕ => superExactPowerCutoff η u (superEpsSeq n) (-(p / 2)) x)
      Filter.atTop (nhds (superPowerCutoff (d := d) η u p x)) := by sorry
