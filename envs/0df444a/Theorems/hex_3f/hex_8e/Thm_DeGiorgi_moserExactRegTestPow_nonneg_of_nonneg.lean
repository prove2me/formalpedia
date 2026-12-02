-- Prove2me | Theorems.hex_3f.hex_8e.Thm_DeGiorgi_moserExactRegTestPow_nonneg_of_nonneg
-- name    : DeGiorgi.moserExactRegTestPow_nonneg_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:42:57.559355+00:00
-- url     : https://prove2.me/theorems/3f8e1db4-838c-5ea0-b85e-a9c280b4ae37
-- title:
--   De Giorgi: moser Exact Reg Test Pow nonneg of nonneg
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow nonneg of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L205-L214
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L205-L214

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestPow_nonneg_of_nonneg
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht0 : 0 ≤ t) (hp : 1 < p) :
    0 ≤ moserExactRegTestPow ε N p t := by sorry
