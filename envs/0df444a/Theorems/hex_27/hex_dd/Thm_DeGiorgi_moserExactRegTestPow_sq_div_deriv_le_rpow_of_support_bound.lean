-- Prove2me | Theorems.hex_27.hex_dd.Thm_DeGiorgi_moserExactRegTestPow_sq_div_deriv_le_rpow_of_support_bound
-- name    : DeGiorgi.moserExactRegTestPow_sq_div_deriv_le_rpow_of_support_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:45:06.054958+00:00
-- url     : https://prove2.me/theorems/27dd555a-5ebe-54c1-b28c-ec6727cc21cd
-- title:
--   De Giorgi: moser Exact Reg Test Pow sq div deriv le rpow of support bound
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow sq div deriv le rpow of support bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L708-L719
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L708-L719

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.moserExactRegTestPow_sq_div_deriv_le_rpow_of_support_bound
    {ε N p : ℝ} {u : E → ℝ} {x : E}
    (hε : 0 < ε) (hp : 1 < p)
    (hbound : max (u x) 0 < N) :
    (moserExactRegTestPow ε N p (max (u x) 0)) ^ 2 /
        deriv (moserExactRegTestPow ε N p) (max (u x) 0) ≤
      (ε + |max (u x) 0|) ^ p / (p - 1) := by sorry
