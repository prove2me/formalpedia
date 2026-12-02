-- Prove2me | Theorems.hex_32.hex_16.Thm_DeGiorgi_moserExactRegPow_contDiff
-- name    : DeGiorgi.moserExactRegPow_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:25.201464+00:00
-- url     : https://prove2.me/theorems/32165745-5c61-5f1f-98b4-c9b0899bc6a3
-- title:
--   De Giorgi: moser Exact Reg Pow cont Diff
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Pow cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L434-L439
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L434-L439

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegPow_contDiff
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞) (moserExactRegPow ε N p) := by sorry
