-- Prove2me | Theorems.hex_25.hex_7c.Thm_DeGiorgi_moserExactRegPowerCutoff_tendsto_powerCutoff_of_support_bound
-- name    : DeGiorgi.moserExactRegPowerCutoff_tendsto_powerCutoff_of_support_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:45:20.896889+00:00
-- url     : https://prove2.me/theorems/257c1eeb-1989-558d-819b-988c3fa308c2
-- title:
--   De Giorgi: moser Exact Reg Power Cutoff tendsto power Cutoff of support bound
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Power Cutoff tendsto power Cutoff of support bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L801-L821
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L801-L821

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.moserExactRegPowerCutoff_tendsto_powerCutoff_of_support_bound
    {u η : E → ℝ} {N p : ℝ} {x : E}
    (hp : 1 < p)
    (hbound : x ∈ tsupport η → max (u x) 0 < N) :
    Tendsto (fun n : ℕ => moserExactRegPowerCutoff η u (moserEpsSeq n) N p x)
      atTop (nhds (moserPowerCutoff (d := d) η u p x)) := by sorry
