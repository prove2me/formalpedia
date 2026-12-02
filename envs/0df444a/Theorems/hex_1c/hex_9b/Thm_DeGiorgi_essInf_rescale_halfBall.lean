-- Prove2me | Theorems.hex_1c.hex_9b.Thm_DeGiorgi_essInf_rescale_halfBall
-- name    : DeGiorgi.essInf_rescale_halfBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:25:49.053552+00:00
-- url     : https://prove2.me/theorems/1c9bf889-2b8b-54fb-809c-e6da479f9575
-- title:
--   De Giorgi: ess Inf rescale half Ball
-- statement:
--   The De Giorgi construction uses the ess Inf rescale half Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L178-L212
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L178-L212

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
set_option maxHeartbeats 5000000

theorem DeGiorgi.essInf_rescale_halfBall
    {x₀ : E} {R : ℝ} (hR : 0 < R) {u : E → ℝ} :
    essInf (fun z : E => u (x₀ + R • z))
        (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))) =
      essInf u (volume.restrict (Metric.ball x₀ (R / 2 : ℝ))) := by sorry
