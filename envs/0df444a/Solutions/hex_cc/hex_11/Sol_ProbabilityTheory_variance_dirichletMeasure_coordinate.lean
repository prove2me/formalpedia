-- Prove2me | solution 1 for ProbabilityTheory.variance_dirichletMeasure_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:49:32.532116+00:00
-- url     : https://prove2.me/submissions/1755681e-700c-4f77-b966-b96d613945bb

module
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_6e.hex_35.Def_Dirichlet_Real_Moments
public import Theorems.hex_d0.hex_00.Thm_ProbabilityTheory_integral_dirichletMeasure_coordinate
public import Theorems.hex_1d.hex_de.Thm_ProbabilityTheory_integral_dirichletMeasure_coordinate_sq
public import Theorems.hex_28.hex_86.Thm_ProbabilityTheory_isProbabilityMeasure_dirichletMeasure
public import Theorems.hex_ef.hex_24.Thm_ProbabilityTheory_memLp_dirichletMeasure_coordinate


set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace ProbabilityTheory
theorem _root_.solution
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (i : ι) :
    ∫ u, (u i - b i / ∑ j, b j) ^ 2 ∂(dirichletMeasure b) =
      (b i) * (∑ j, b j - b i) / ((∑ j, b j) ^ 2 * (∑ j, b j + 1)) := by
  let : Nonempty ι := ⟨i⟩
  let : IsProbabilityMeasure (dirichletMeasure b) := isProbabilityMeasure_dirichletMeasure hb
  have hmean := integral_dirichletMeasure_coordinate hb i
  have hsquare := integral_dirichletMeasure_coordinate_sq hb i
  calc
    _ = variance (fun u : ι → ℝ => u i) (dirichletMeasure b) := by
      rw [variance_eq_integral (measurable_pi_apply i).aemeasurable, hmean]
    _ = (∫ u, u i ^ 2 ∂dirichletMeasure b) -
        (∫ u, u i ∂dirichletMeasure b) ^ 2 :=
      variance_eq_sub (memLp_dirichletMeasure_coordinate hb i 2)
    _ = _ := by
      rw [hsquare, hmean]
      have hS : 0 < ∑ k, b k :=
        Finset.sum_pos (fun k _ => hb k) Finset.univ_nonempty
      field_simp
      ring
end ProbabilityTheory
