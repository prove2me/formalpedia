-- Prove2me | solution 1 for DirichletTransform.regCarlsonDirichletAverage_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:56:19.988722+00:00
-- url     : https://prove2.me/submissions/3f4463bf-7ce0-476d-95ea-56b841ff25c1

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Theorems.hex_99.hex_c0.Thm_ProbabilityTheory_regDirichletIntegral_smul


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (b z : ι → ℂ) (c : ℂ) (f : ℂ → ℂ) :
    regCarlsonDirichletAverage b z (fun w => c * f w) =
      c * regCarlsonDirichletAverage b z f := by
  unfold regCarlsonDirichletAverage
  exact regDirichletIntegral_smul b _ c
end DirichletTransform
