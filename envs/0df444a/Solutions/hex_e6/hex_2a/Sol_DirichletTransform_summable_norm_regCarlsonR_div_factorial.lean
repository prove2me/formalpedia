-- Prove2me | solution 1 for DirichletTransform.summable_norm_regCarlsonR_div_factorial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:33:01.183135+00:00
-- url     : https://prove2.me/submissions/b36ff114-b0c1-4858-ae3c-dbb72f822441

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Theorems.hex_2f.hex_95.Thm_DirichletTransform_exists_summable_norm_regCarlsonR_div_factorial_on_compact_parameters


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (z b : ι → ℂ) :
    Summable fun n : ℕ ↦ ‖(Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b‖ := by
  obtain ⟨M, hM, hbound⟩ :=
    exists_summable_norm_regCarlsonR_div_factorial_on_compact_parameters z
      (isCompact_singleton (x := b))
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ hbound n b (Set.mem_singleton b)) hM
end DirichletTransform
