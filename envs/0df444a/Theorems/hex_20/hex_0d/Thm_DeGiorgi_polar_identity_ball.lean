-- Prove2me | Theorems.hex_20.hex_0d.Thm_DeGiorgi_polar_identity_ball
-- name    : DeGiorgi.polar_identity_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:41:47.026078+00:00
-- url     : https://prove2.me/theorems/200dffa5-1eb6-5b1c-b026-8dc6214f58e1
-- title:
--   De Giorgi: polar identity ball
-- statement:
--   The De Giorgi construction uses the polar identity ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L353-L379
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L353-L379

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.polar_identity_ball
    {R : ℝ} (hR : 0 < R) {f : E → ℝ}
    (hf : IntegrableOn (fun z => f z * ‖z‖ ^ (1 - (d : ℝ))) (Metric.ball (0 : E) R) volume) :
    ∫ ω in Set.univ,
      (∫ s in Set.Ioo (0 : ℝ) R, f (s • (ω : E)))
      ∂(volume : Measure E).toSphere =
    ∫ z in Metric.ball (0 : E) R, f z * ‖z‖ ^ (1 - (d : ℝ)) ∂volume := by sorry
