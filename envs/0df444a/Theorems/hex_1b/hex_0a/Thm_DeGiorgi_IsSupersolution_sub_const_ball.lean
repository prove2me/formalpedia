-- Prove2me | Theorems.hex_1b.hex_0a.Thm_DeGiorgi_IsSupersolution_sub_const_ball
-- name    : DeGiorgi.IsSupersolution.sub_const_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:04.128307+00:00
-- url     : https://prove2.me/theorems/1b0abb4e-c10a-51cd-9982-133f4c49d3f2
-- title:
--   Is Supersolution: sub const ball
-- statement:
--   The Is Supersolution construction uses the sub const ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L549-L568
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L549-L568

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

theorem DeGiorgi.IsSupersolution.sub_const_ball
    {c : E} {r : ℝ} (_hr : 0 < r)
    {A : EllipticCoeff d (Metric.ball c r)} {u : E → ℝ}
    (hsuper : IsSupersolution A u) (k : ℝ) :
    IsSupersolution A (fun x => u x - k) := by sorry
