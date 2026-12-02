-- Prove2me | Theorems.hex_0c.hex_f7.Thm_DeGiorgi_moserExactRegTestPow_eq_shifted_of_nonneg_le_N
-- name    : DeGiorgi.moserExactRegTestPow_eq_shifted_of_nonneg_le_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:37:47.215953+00:00
-- url     : https://prove2.me/theorems/0cf75c0f-6ff7-51f5-81d3-c4a43b7bacbd
-- title:
--   De Giorgi: moser Exact Reg Test Pow eq shifted of nonneg le N
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow eq shifted of nonneg le N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L395-L398
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L395-L398

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestPow_eq_shifted_of_nonneg_le_N
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (htN : t ≤ N) :
    moserExactRegTestPow ε N p t = (ε + t) ^ (p - 1) - ε ^ (p - 1) := by sorry
