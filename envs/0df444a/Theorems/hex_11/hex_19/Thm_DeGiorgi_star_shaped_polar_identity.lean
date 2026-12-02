-- Prove2me | Theorems.hex_11.hex_19.Thm_DeGiorgi_star_shaped_polar_identity
-- name    : DeGiorgi.star_shaped_polar_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:42:01.230169+00:00
-- url     : https://prove2.me/theorems/11190324-558e-53e5-9340-49c03c880d38
-- title:
--   De Giorgi: star shaped polar identity
-- statement:
--   The De Giorgi construction uses the star shaped polar identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L433-L513
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L433-L513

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

theorem DeGiorgi.star_shaped_polar_identity
    {R : ℝ} (hR : 0 < R) {x : E} (hx : x ∈ Metric.ball (0 : E) R)
    {f : E → ℝ} (hf : IntegrableOn (fun y => f y * ‖y - x‖ ^ (1 - (d : ℝ)))
      (Metric.ball (0 : E) R) volume) :
    ∫ ω in Set.univ,
      (∫ s in Set.Ioo (0 : ℝ) (2 * R),
        (Metric.ball (0 : E) R).indicator (fun y => f y) (x + s • (ω : E)))
      ∂(volume : Measure E).toSphere =
    ∫ y in Metric.ball (0 : E) R, f y * ‖y - x‖ ^ (1 - (d : ℝ)) ∂volume := by sorry
