-- Prove2me | solution 1 for DirichletTransform.hasSum_regCarlsonSSeries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:44:40.459423+00:00
-- url     : https://prove2.me/submissions/a907f253-28a0-4765-9f01-d481ff7a9581

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Theorems.hex_36.hex_15.Thm_DirichletTransform_regCarlsonSSeries_eq_tsum_regCarlsonR
public import Theorems.hex_e6.hex_2a.Thm_DirichletTransform_summable_norm_regCarlsonR_div_factorial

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
    HasSum (fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b)
      (regCarlsonSSeries z b) := by
  rw [regCarlsonSSeries_eq_tsum_regCarlsonR]
  exact (summable_norm_regCarlsonR_div_factorial z b).of_norm.hasSum
end DirichletTransform
