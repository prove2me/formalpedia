-- Prove2me | solution 1 for DirichletTransform.hasFDerivAt_carlsonSimplex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:44.831264+00:00
-- url     : https://prove2.me/submissions/5f70e8f4-2b39-46a6-8ec9-3824bfa9fa31

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Theorems.hex_02.hex_55.Thm_DirichletTransform_carlsonSimplexCLM_apply

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (z : ι → ℂ) (u : ι → ℝ) :
    HasFDerivAt (carlsonAffineForm z) (carlsonSimplexCLM z) u := by
  convert! (carlsonSimplexCLM z).hasFDerivAt (x := u) using 1
  funext v
  exact (carlsonSimplexCLM_apply z v).symm
end DirichletTransform
