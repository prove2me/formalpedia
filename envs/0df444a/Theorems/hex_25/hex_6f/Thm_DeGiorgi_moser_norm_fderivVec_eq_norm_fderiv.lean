-- Prove2me | Theorems.hex_25.hex_6f.Thm_DeGiorgi_moser_norm_fderivVec_eq_norm_fderiv
-- name    : DeGiorgi.moser_norm_fderivVec_eq_norm_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:34:47.776514+00:00
-- url     : https://prove2.me/theorems/256f0e10-6e0f-571a-8ad8-8922f010a924
-- title:
--   De Giorgi: moser norm fderiv Vec eq norm fderiv
-- statement:
--   The De Giorgi construction uses the moser norm fderiv Vec eq norm fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L52-L56
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L52-L56

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.moser_norm_fderivVec_eq_norm_fderiv
    {η : E → ℝ} {x : E} :
    ‖moserFderivVec η x‖ = ‖fderiv ℝ η x‖ := by sorry
