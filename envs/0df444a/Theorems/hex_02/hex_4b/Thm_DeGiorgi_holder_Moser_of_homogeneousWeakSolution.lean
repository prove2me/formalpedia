-- Prove2me | Theorems.hex_02.hex_4b.Thm_DeGiorgi_holder_Moser_of_homogeneousWeakSolution
-- name    : DeGiorgi.holder_Moser_of_homogeneousWeakSolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T01:03:20.103146+00:00
-- url     : https://prove2.me/theorems/024b1f81-ace2-5948-bf3a-3fba499d1e14
-- title:
--   De Giorgi: holder Moser of homogeneous Weak Solution
-- statement:
--   Moser interior Hölder regularity for homogeneous local weak solutions.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/PublicEstimate.lean#L60-L77
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/PublicEstimate.lean#L60-L77

import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
import Definitions.hex_95.hex_58.Def_DeGiorgi_Holder_PublicEstimate
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))

theorem DeGiorgi.holder_Moser_of_homogeneousWeakSolution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hweak : IsHomogeneousWeakSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume) :
    ∃ v : E → ℝ,
      (∀ᵐ x ∂μ1, v x = u x) ∧
      ∃ α > 0,
        Real.exp (-(C_holder_Moser d * A.1.Λ ^ ((1 : ℝ) / 2))) ≤ α ∧
        ∀ x ∈ Metric.ball (0 : E) (1 / 2 : ℝ),
        ∀ y ∈ Metric.ball (0 : E) (1 / 2 : ℝ),
          |v x - v y| ≤
            C_holder_Moser d * A.1.Λ ^ ((d : ℝ) / (2 * p₀)) *
              (p₀ / (p₀ - 1)) ^ ((d : ℝ) / p₀) *
              (∫ z in Metric.ball (0 : E) 1, |u z| ^ p₀ ∂volume) ^ ((1 : ℝ) / p₀) *
              ‖x - y‖ ^ α := by sorry
