-- Prove2me | Theorems.hex_15.hex_2b.Thm_DeGiorgi_memH01_indicator_ball_of_closedBall_subset
-- name    : DeGiorgi.memH01_indicator_ball_of_closedBall_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:43.384689+00:00
-- url     : https://prove2.me/theorems/152bb26f-fa8e-564d-915b-7cc8907660f5
-- title:
--   De Giorgi: mem H01 indicator ball of closed Ball subset
-- statement:
--   The De Giorgi construction uses the mem H01 indicator ball of closed Ball subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L241-L271
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L241-L271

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

theorem DeGiorgi.memH01_indicator_ball_of_closedBall_subset
    {Ω : Set E} (hΩ : IsOpen Ω)
    {c : E} {r : ℝ} (_hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ Ω)
    {φ : E → ℝ} (hφ0 : MemH01 φ (Metric.ball c r)) :
    MemH01 ((Metric.ball c r).indicator φ) Ω := by sorry
