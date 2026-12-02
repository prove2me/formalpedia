-- Prove2me | Theorems.hex_3a.hex_d5.Thm_DeGiorgi_affine_preimage_ball_mul
-- name    : DeGiorgi.affine_preimage_ball_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:39.991629+00:00
-- url     : https://prove2.me/theorems/3ad5be46-4c36-54d3-805a-76e6ec0d71f0
-- title:
--   De Giorgi: affine preimage ball mul
-- statement:
--   The De Giorgi construction uses the affine preimage ball mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L65-L94
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L65-L94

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

theorem DeGiorgi.affine_preimage_ball_mul
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) :
    (fun z : E => x₀ + R • z) ⁻¹' Metric.ball x₀ (R * ρ) = Metric.ball (0 : E) ρ := by sorry
