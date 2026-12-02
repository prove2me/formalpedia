-- Prove2me | Theorems.hex_1e.hex_39.Thm_DeGiorgi_setAverage_closedBall_eq_ball_of_pos
-- name    : DeGiorgi.setAverage_closedBall_eq_ball_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:18.858757+00:00
-- url     : https://prove2.me/theorems/1e399528-6936-5eea-a23c-66a46b1f18b8
-- title:
--   De Giorgi: set Average closed Ball eq ball of pos
-- statement:
--   The De Giorgi construction uses the set Average closed Ball eq ball of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L135-L138
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L135-L138

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.setAverage_closedBall_eq_ball_of_pos
    {u : E → ℝ} (x : E) {r : ℝ} (hr : 0 < r) :
    ⨍ z in Metric.closedBall x r, u z ∂volume = ⨍ z in Metric.ball x r, u z ∂volume := by sorry
