-- Prove2me | solution 1 for DirichletTransform.regCarlsonRPolynomial_eq_pochhammer_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:01:52.258303+00:00
-- url     : https://prove2.me/submissions/14bb8624-18f6-4a7d-95ee-182d9e8f9b68

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Theorems.hex_b4.hex_3d.Thm_DirichletTransform_regCarlsonRPolynomial_eq_sum_support
public import Theorems.hex_98.hex_5a.Thm_DirichletTransform_regDirichletMonomialTransform_eq


set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (b z : ι → ℂ) :
    regCarlsonRPolynomial n b z =
      ∑ m ∈ (carlsonPowerPolynomial n z).support,
        ((m.multinomial : ℂ) * m.prod (fun i e ↦ z i ^ e)) *
          ((∏ i, (ascPochhammer ℂ (m i)).eval (b i)) *
            (Gamma (∑ i, (b i + m i : ℂ)))⁻¹) := by
  rw [regCarlsonRPolynomial_eq_sum_support]
  apply Finset.sum_congr rfl
  intro m _
  rw [regDirichletMonomialTransform_eq]
end DirichletTransform
