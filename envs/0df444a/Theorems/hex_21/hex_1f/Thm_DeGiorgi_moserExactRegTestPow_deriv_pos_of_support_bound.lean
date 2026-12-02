-- Prove2me | Theorems.hex_21.hex_1f.Thm_DeGiorgi_moserExactRegTestPow_deriv_pos_of_support_bound
-- name    : DeGiorgi.moserExactRegTestPow_deriv_pos_of_support_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:44:59.988334+00:00
-- url     : https://prove2.me/theorems/211fc994-daea-526d-8538-b582863b640a
-- title:
--   De Giorgi: moser Exact Reg Test Pow deriv pos of support bound
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow deriv pos of support bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L686-L692
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L686-L692

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.moserExactRegTestPow_deriv_pos_of_support_bound
    {ε N p : ℝ} {u : E → ℝ} {x : E}
    (hε : 0 < ε) (hp : 1 < p)
    (hbound : max (u x) 0 < N) :
    0 < deriv (moserExactRegTestPow ε N p) (max (u x) 0) := by sorry
