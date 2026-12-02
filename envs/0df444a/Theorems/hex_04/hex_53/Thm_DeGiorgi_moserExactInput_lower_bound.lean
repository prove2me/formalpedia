-- Prove2me | Theorems.hex_04.hex_53.Thm_DeGiorgi_moserExactInput_lower_bound
-- name    : DeGiorgi.moserExactInput_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:15.715854+00:00
-- url     : https://prove2.me/theorems/0453e554-136c-51d7-af55-5a2d427f2cb2
-- title:
--   De Giorgi: moser Exact Input lower bound
-- statement:
--   The De Giorgi construction uses the moser Exact Input lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L303-L356
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L303-L356

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactInput_lower_bound
    {ε N t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    -ε / 2 ≤ moserExactInput ε N t := by sorry
