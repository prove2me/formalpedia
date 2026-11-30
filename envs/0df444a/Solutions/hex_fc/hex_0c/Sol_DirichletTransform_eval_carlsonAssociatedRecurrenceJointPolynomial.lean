-- Prove2me | solution 1 for DirichletTransform.eval_carlsonAssociatedRecurrenceJointPolynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:38.749454+00:00
-- url     : https://prove2.me/submissions/25ef3cf0-34f3-4ef8-8785-dba76a205e72

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_21.hex_c6.Def_SeveralComplexVariables_PolynomialDerivatives
public import Definitions.hex_95.hex_14.Def_Carlson_R_Recurrence_JointCoefficients
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii


section
open Complex Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι] in
private theorem eval_recurrencePochhammer (n : ℕ)
    (p : MvPolynomial (Option (ι ⊕ ι)) ℂ) (w : Option (ι ⊕ ι) → ℂ) :
    (recurrencePochhammer n p).eval w = (ascPochhammer ℂ n).eval (p.eval w) := by
  unfold recurrencePochhammer
  rw [Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval w).comp MvPolynomial.C = RingHom.id ℂ := by
    ext c
    simp
  rw [hc]
  rfl
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (a : ℂ) (b z : ι → ℂ) :
    (carlsonAssociatedRecurrenceJointPolynomial (ι := ι) n).eval (carlsonRecurrencePoint a b z) =
      (carlsonAssociatedRecurrencePolynomial n a ((∑ i, b i) - a) b).eval z := by
  simp only [carlsonAssociatedRecurrenceJointPolynomial, carlsonAssociatedRecurrencePolynomial]
  split_ifs <;>
    simp [eval_recurrencePochhammer, MvPolynomial.eval_rename, carlsonRecurrencePoint,
      Function.comp_def]
end DirichletTransform
