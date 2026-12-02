-- Prove2me | Theorems.hex_12.hex_a3.Thm_DeGiorgi_supersolutionInvBoundPow_nonneg
-- name    : DeGiorgi.supersolutionInvBoundPow_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:19:38.075136+00:00
-- url     : https://prove2.me/theorems/12a37dd4-9663-5709-a98b-9b697638b7fe
-- title:
--   De Giorgi: supersolution Inv Bound Pow nonneg
-- statement:
--   The De Giorgi construction uses the supersolution Inv Bound Pow nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L425-L435
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L425-L435

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.supersolutionInvBoundPow_nonneg
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} :
    0 ≤
      C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 + 1) ^ ((d : ℝ) / 2) *
        ∫ x in Metric.ball (0 : E) 1, |(u x)⁻¹| ^ p₀ ∂volume := by sorry
