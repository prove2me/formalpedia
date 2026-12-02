-- Prove2me | Theorems.hex_24.hex_d3.Thm_DeGiorgi_moserExactRegTestPow_nonneg_of_nonneg_le_N
-- name    : DeGiorgi.moserExactRegTestPow_nonneg_of_nonneg_le_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:00.412638+00:00
-- url     : https://prove2.me/theorems/24d30454-861d-5771-9a2c-5d54bb7eb336
-- title:
--   De Giorgi: moser Exact Reg Test Pow nonneg of nonneg le N
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow nonneg of nonneg le N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L198-L203
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L198-L203

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestPow_nonneg_of_nonneg_le_N
    {ε N p t : ℝ} (hε : 0 < ε) (_hN : 0 ≤ N) (ht0 : 0 ≤ t) (htN : t ≤ N) (hp : 1 < p) :
    0 ≤ moserExactRegTestPow ε N p t := by sorry
