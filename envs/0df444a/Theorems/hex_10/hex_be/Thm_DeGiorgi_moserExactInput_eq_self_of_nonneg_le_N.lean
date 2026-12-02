-- Prove2me | Theorems.hex_10.hex_be.Thm_DeGiorgi_moserExactInput_eq_self_of_nonneg_le_N
-- name    : DeGiorgi.moserExactInput_eq_self_of_nonneg_le_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:28.411186+00:00
-- url     : https://prove2.me/theorems/10be9cd8-ae8e-558c-9b11-cf166c40b68a
-- title:
--   De Giorgi: moser Exact Input eq self of nonneg le N
-- statement:
--   The De Giorgi construction uses the moser Exact Input eq self of nonneg le N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L285-L293
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L285-L293

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactInput_eq_self_of_nonneg_le_N
    {ε N t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (htN : t ≤ N) :
    moserExactInput ε N t = t := by sorry
