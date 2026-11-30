-- Prove2me | solution 1 for SeveralComplexVariables.mem_closedPolydiscWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:24:12.360317+00:00
-- url     : https://prove2.me/submissions/6b292842-c511-41bb-b4cf-cd99ceba8af8

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {ι : Type*} {c z : ι → ℂ} {r : ι → ℝ} :
    z ∈ closedPolydiscWithRadii c r ↔ ∀ i, dist (z i) (c i) ≤ r i := by
  simp [closedPolydiscWithRadii, mem_closedBall]
end SeveralComplexVariables
