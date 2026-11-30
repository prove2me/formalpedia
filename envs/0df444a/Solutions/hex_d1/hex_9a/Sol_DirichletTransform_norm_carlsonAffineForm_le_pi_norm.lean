-- Prove2me | solution 1 for DirichletTransform.norm_carlsonAffineForm_le_pi_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:57.156309+00:00
-- url     : https://prove2.me/submissions/08a9cca8-5781-45d2-81e8-0cbc7a6b00c0

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Theorems.hex_54.hex_e6.Thm_DirichletTransform_carlsonAffineFormCLM_apply
public import Theorems.hex_6b.hex_1d.Thm_DirichletTransform_norm_carlsonAffineFormCLM_le_one

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (z : ι → ℂ)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    ‖carlsonAffineForm z u‖ ≤ ‖z‖ := by
  simpa only [carlsonAffineFormCLM_apply, one_mul] using
    ((carlsonAffineFormCLM u).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (norm_carlsonAffineFormCLM_le_one hu) (norm_nonneg z))
end DirichletTransform
