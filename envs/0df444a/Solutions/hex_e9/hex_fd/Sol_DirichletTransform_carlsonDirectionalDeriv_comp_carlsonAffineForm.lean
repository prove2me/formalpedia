-- Prove2me | solution 1 for DirichletTransform.carlsonDirectionalDeriv_comp_carlsonAffineForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:19:14.329421+00:00
-- url     : https://prove2.me/submissions/92fc0c65-ffaa-4b66-83f7-299e7aa73c26

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
public import Theorems.hex_b1.hex_0d.Thm_DirichletTransform_carlsonPartialDeriv_comp_carlsonAffineForm

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletTransform
open Complex
open scoped Classical
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (a : ι → ℂ) {f : ℂ → ℂ} {f' : ℂ} {z : ι → ℂ} {u : ι → ℝ}
    (hf : HasDerivAt f f' (carlsonAffineForm z u)) :
    carlsonDirectionalDeriv a (fun z => f (carlsonAffineForm z u)) z =
      (∑ i, a i * (u i : ℂ)) * f' := by
  unfold carlsonDirectionalDeriv
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [carlsonPartialDeriv_comp_carlsonAffineForm i hf]
  ring
end DirichletTransform
