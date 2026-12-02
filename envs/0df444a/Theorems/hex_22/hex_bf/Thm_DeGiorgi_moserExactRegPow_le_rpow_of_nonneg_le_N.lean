-- Prove2me | Theorems.hex_22.hex_bf.Thm_DeGiorgi_moserExactRegPow_le_rpow_of_nonneg_le_N
-- name    : DeGiorgi.moserExactRegPow_le_rpow_of_nonneg_le_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:32.77364+00:00
-- url     : https://prove2.me/theorems/22bf52d7-3601-5a48-ac74-cedc780b71cb
-- title:
--   De Giorgi: moser Exact Reg Pow le rpow of nonneg le N
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Pow le rpow of nonneg le N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L611-L616
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L611-L616

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegPow_le_rpow_of_nonneg_le_N
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (htN : t ≤ N) (_hp : 0 < p) :
    moserExactRegPow ε N p t ≤ (ε + t) ^ (p / 2) := by sorry
