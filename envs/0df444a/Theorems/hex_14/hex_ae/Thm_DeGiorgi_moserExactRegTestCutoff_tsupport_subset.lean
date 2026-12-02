-- Prove2me | Theorems.hex_14.hex_ae.Thm_DeGiorgi_moserExactRegTestCutoff_tsupport_subset
-- name    : DeGiorgi.moserExactRegTestCutoff_tsupport_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:44:30.629507+00:00
-- url     : https://prove2.me/theorems/14aefb47-2687-59e8-912c-55e62cea5919
-- title:
--   De Giorgi: moser Exact Reg Test Cutoff tsupport subset
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Cutoff tsupport subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L303-L308
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L303-L308

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.moserExactRegTestCutoff_tsupport_subset
    {u η : E → ℝ} {ε N p : ℝ}
    (hη_sub : tsupport η ⊆ Metric.ball (0 : E) 1) :
    tsupport (moserExactRegTestCutoff η u ε N p) ⊆ Metric.ball (0 : E) 1 := by sorry
