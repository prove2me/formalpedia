-- Prove2me | Theorems.hex_00.hex_c4.Thm_DeGiorgi_moserExactRegTestPow_deriv_eq_shifted
-- name    : DeGiorgi.moserExactRegTestPow_deriv_eq_shifted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:01.261695+00:00
-- url     : https://prove2.me/theorems/00c447ae-635f-52db-8126-57e840425fce
-- title:
--   De Giorgi: moser Exact Reg Test Pow deriv eq shifted
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow deriv eq shifted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L550-L553
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L550-L553

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestPow_deriv_eq_shifted
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (htN : t < N) :
    deriv (moserExactRegTestPow ε N p) t = (p - 1) * (ε + t) ^ (p - 2) := by sorry
