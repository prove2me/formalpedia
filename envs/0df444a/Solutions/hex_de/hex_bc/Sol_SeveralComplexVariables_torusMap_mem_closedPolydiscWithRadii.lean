-- Prove2me | solution 1 for SeveralComplexVariables.torusMap_mem_closedPolydiscWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:20.311757+00:00
-- url     : https://prove2.me/submissions/e84c41fe-2d49-4c3c-963a-82240d56b1fd

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_77.hex_f8.Thm_SeveralComplexVariables_torusMap_coord_normWithRadii
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {n : ℕ} {c : Fin n → ℂ} {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (θ : Fin n → ℝ) :
    torusMap c r θ ∈ closedPolydiscWithRadii c r := by
  exact mem_closedPolydiscWithRadii.mpr fun i => by
    rw [dist_eq_norm, torusMap_coord_normWithRadii hr]
end SeveralComplexVariables
