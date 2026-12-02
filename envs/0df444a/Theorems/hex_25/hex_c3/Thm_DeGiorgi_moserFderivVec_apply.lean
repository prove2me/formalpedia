-- Prove2me | Theorems.hex_25.hex_c3.Thm_DeGiorgi_moserFderivVec_apply
-- name    : DeGiorgi.moserFderivVec_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:34:45.330441+00:00
-- url     : https://prove2.me/theorems/25c3350e-fed2-5f36-939f-95c5a0d82bb1
-- title:
--   De Giorgi: moser Fderiv Vec apply
-- statement:
--   The De Giorgi construction uses the moser Fderiv Vec apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L39-L49
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L39-L49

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

theorem DeGiorgi.moserFderivVec_apply
    {η : E → ℝ} {x : E} (i : Fin d) :
    moserFderivVec η x i = (fderiv ℝ η x) (EuclideanSpace.single i 1) := by sorry
