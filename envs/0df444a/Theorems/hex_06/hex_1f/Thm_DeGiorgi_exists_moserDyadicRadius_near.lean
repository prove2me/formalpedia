-- Prove2me | Theorems.hex_06.hex_1f.Thm_DeGiorgi_exists_moserDyadicRadius_near
-- name    : DeGiorgi.exists_moserDyadicRadius_near
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:59:27.394177+00:00
-- url     : https://prove2.me/theorems/061f0173-197a-5401-b9cc-ebbe35c4a2d0
-- title:
--   De Giorgi: exists moser Dyadic Radius near
-- statement:
--   The De Giorgi construction uses the exists moser Dyadic Radius near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L350-L362
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L350-L362

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))

theorem DeGiorgi.exists_moserDyadicRadius_near
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ (1 / 4 : ℝ)) :
    ∃ n : ℕ, moserDyadicRadius (n + 1) < δ ∧ δ ≤ moserDyadicRadius n := by sorry
