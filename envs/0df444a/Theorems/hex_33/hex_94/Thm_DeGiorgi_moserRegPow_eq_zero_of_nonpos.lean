-- Prove2me | Theorems.hex_33.hex_94.Thm_DeGiorgi_moserRegPow_eq_zero_of_nonpos
-- name    : DeGiorgi.moserRegPow_eq_zero_of_nonpos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:00.168226+00:00
-- url     : https://prove2.me/theorems/3394b4be-5c03-5952-a7c8-a830fee9306f
-- title:
--   De Giorgi: moser Reg Pow eq zero of nonpos
-- statement:
--   The De Giorgi construction uses the moser Reg Pow eq zero of nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L140-L144
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L140-L144

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserRegPow_eq_zero_of_nonpos
    {ε N p t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht : t ≤ 0) :
    moserRegPow ε N p t = 0 := by sorry
