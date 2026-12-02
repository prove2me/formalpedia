-- Prove2me | Theorems.hex_00.hex_ee.Thm_DeGiorgi_crossover_estimate
-- name    : DeGiorgi.crossover_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:45:39.845654+00:00
-- url     : https://prove2.me/theorems/00ee36a0-3ed9-5bc3-8bc1-43b9788da7ab
-- title:
--   De Giorgi: crossover estimate
-- statement:
--   Crossover estimate bridging positive and negative powers of a positive
--   supersolution.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/PublicEstimate.lean#L30-L157
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/PublicEstimate.lean#L30-L157

import Definitions.hex_8b.hex_6d.Def_DeGiorgi_Crossover_ProductBound
import Definitions.hex_6e.hex_1c.Def_DeGiorgi_Crossover_PublicEstimate
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)

theorem DeGiorgi.crossover_estimate
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u) :
    (⨍ x in Metric.ball (0 : E) (1 / 2 : ℝ),
        |u x| ^ (c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)) ∂volume) *
      (⨍ x in Metric.ball (0 : E) (1 / 2 : ℝ),
        |u x| ^ (-(c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2))) ∂volume) ≤
        C_crossover' d := by sorry
