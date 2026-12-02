-- Prove2me | Theorems.hex_1e.hex_a5.Thm_DeGiorgi_moserExactRegTestPow_zero
-- name    : DeGiorgi.moserExactRegTestPow_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:14.298738+00:00
-- url     : https://prove2.me/theorems/1ea5beef-2ff3-57bc-9e5f-e5e44e0e8c03
-- title:
--   De Giorgi: moser Exact Reg Test Pow zero
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L260-L264
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L260-L264

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestPow_zero
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    moserExactRegTestPow ε N p 0 = 0 := by sorry
