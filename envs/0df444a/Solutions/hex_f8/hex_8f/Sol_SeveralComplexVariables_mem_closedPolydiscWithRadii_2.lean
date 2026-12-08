-- Prove2me | solution 2 for SeveralComplexVariables.mem_closedPolydiscWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:00:21.564398+00:00
-- url     : https://prove2.me/submissions/f29818f6-08ea-4a74-934c-c2c2a67f517d

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem solution {ι : Type*} {c z : ι → ℂ} {r : ι → ℝ} :
    z ∈ closedPolydiscWithRadii c r ↔ ∀ i, dist (z i) (c i) ≤ r i := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold closedPolydiscWithRadii; try unfold dist; first | tauto | simp_all | grind | aesop)
