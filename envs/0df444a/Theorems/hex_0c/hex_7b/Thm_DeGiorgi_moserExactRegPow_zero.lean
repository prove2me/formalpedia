-- Prove2me | Theorems.hex_0c.hex_7b.Thm_DeGiorgi_moserExactRegPow_zero
-- name    : DeGiorgi.moserExactRegPow_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:44:06.359224+00:00
-- url     : https://prove2.me/theorems/0c7bd2d0-67e3-5468-b8f0-7f327cd36582
-- title:
--   De Giorgi: moser Exact Reg Pow zero
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Pow zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L254-L258
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L254-L258

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegPow_zero
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    moserExactRegPow ε N p 0 = 0 := by sorry
