-- Prove2me | Theorems.hex_02.hex_3e.Thm_DeGiorgi_le_essInf_of_ae_bdd
-- name    : DeGiorgi.le_essInf_of_ae_bdd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:44:54.481728+00:00
-- url     : https://prove2.me/theorems/023ec8c9-bc2f-514f-b8ce-15ee2e0312af
-- title:
--   De Giorgi: le ess Inf of ae bdd
-- statement:
--   The De Giorgi construction uses the le ess Inf of ae bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L99-L126
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L99-L126

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.le_essInf_of_ae_bdd
    {μ : Measure E} (hμ : μ ≠ 0)
    {u : E → ℝ} {c C : ℝ}
    (hlow : ∀ᵐ x ∂ μ, c ≤ u x)
    (hupp : ∀ᵐ x ∂ μ, u x ≤ C) :
    c ≤ essInf u μ := by sorry
