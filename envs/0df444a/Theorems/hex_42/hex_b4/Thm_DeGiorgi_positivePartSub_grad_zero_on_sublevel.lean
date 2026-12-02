-- Prove2me | Theorems.hex_42.hex_b4.Thm_DeGiorgi_positivePartSub_grad_zero_on_sublevel
-- name    : DeGiorgi.positivePartSub_grad_zero_on_sublevel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:34:45.247732+00:00
-- url     : https://prove2.me/theorems/42b4eb55-152d-59c2-865d-387d8870247c
-- title:
--   De Giorgi: positive Part Sub grad zero on sublevel
-- statement:
--   The De Giorgi construction uses the positive Part Sub grad zero on sublevel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L823-L841
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L823-L841

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.positivePartSub_grad_zero_on_sublevel
    {Ω : Set E}
    (hΩ : IsOpen Ω)
    {u : E → ℝ} {k : ℝ}
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), u x ≤ k → hw_trunc.weakGrad x = 0 := by sorry
