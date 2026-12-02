-- Prove2me | Theorems.hex_0e.hex_21.Thm_DeGiorgi_sphere_radial_integral_ball
-- name    : DeGiorgi.sphere_radial_integral_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:41:45.214662+00:00
-- url     : https://prove2.me/theorems/0e2121f5-6f86-557e-94c2-517e3a93ef6b
-- title:
--   De Giorgi: sphere radial integral ball
-- statement:
--   The De Giorgi construction uses the sphere radial integral ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L264-L351
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Poincare.lean#L264-L351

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

theorem DeGiorgi.sphere_radial_integral_ball
    {R : ℝ} (_hR : 0 < R) {F : E → ℝ}
    (hF : IntegrableOn F (Metric.ball (0 : E) R) volume) :
    ∫ z in Metric.ball (0 : E) R, F z ∂volume =
    ∫ ω in Set.univ,
      (∫ r in Set.Ioo (0 : ℝ) R, r ^ (d - 1 : ℕ) • F (r • (ω : E)))
      ∂(volume : Measure E).toSphere := by sorry
