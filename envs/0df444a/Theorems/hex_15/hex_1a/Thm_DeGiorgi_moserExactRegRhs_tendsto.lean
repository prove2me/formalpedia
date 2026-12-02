-- Prove2me | Theorems.hex_15.hex_1a.Thm_DeGiorgi_moserExactRegRhs_tendsto
-- name    : DeGiorgi.moserExactRegRhs_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:45:22.518057+00:00
-- url     : https://prove2.me/theorems/151a8a5a-f553-5b77-9260-5abcac353a0e
-- title:
--   De Giorgi: moser Exact Reg Rhs tendsto
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Rhs tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L824-L834
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L824-L834

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.moserExactRegRhs_tendsto
    {u : E → ℝ} {p : ℝ} {x : E}
    (hp : 1 < p) :
    Tendsto (fun n : ℕ => (moserEpsSeq n + |max (u x) 0|) ^ p)
      atTop (nhds (|max (u x) 0| ^ p)) := by sorry
