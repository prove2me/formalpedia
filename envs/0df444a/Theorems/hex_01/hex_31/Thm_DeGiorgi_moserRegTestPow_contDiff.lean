-- Prove2me | Theorems.hex_01.hex_31.Thm_DeGiorgi_moserRegTestPow_contDiff
-- name    : DeGiorgi.moserRegTestPow_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:01.287049+00:00
-- url     : https://prove2.me/theorems/0131d728-a78f-5310-8b38-f8ef027552b1
-- title:
--   De Giorgi: moser Reg Test Pow cont Diff
-- statement:
--   The De Giorgi construction uses the moser Reg Test Pow cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L186-L212
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L186-L212

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserRegTestPow_contDiff {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞) (moserRegTestPow ε N p) := by sorry
