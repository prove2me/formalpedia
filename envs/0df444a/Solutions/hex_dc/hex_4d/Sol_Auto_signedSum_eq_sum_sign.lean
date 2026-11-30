-- Prove2me | solution 1 for Auto.signedSum_eq_sum_sign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:24:13.437541+00:00
-- url     : https://prove2.me/submissions/28f19884-800c-4a7e-b98f-b5cf7f03708c

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (m : Fin N) (x : α) :
    signedSum f m x = -∑ n : Fin N, (((n : ℤ) - (m : ℤ)).sign : ℂ) * f n x := by
  rw [signedSum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rcases lt_trichotomy n m with h | h | h
  · have hs : ((n : ℤ) - (m : ℤ)).sign = -1 := by
      refine Int.sign_eq_neg_one_of_neg ?_
      have := (Fin.lt_def).mp h
      omega
    rw [hs, if_pos h, if_neg (asymm h)]
    push_cast
    ring
  · subst h
    simp
  · have hs : ((n : ℤ) - (m : ℤ)).sign = 1 := by
      refine Int.sign_eq_one_of_pos ?_
      have := (Fin.lt_def).mp h
      omega
    rw [hs, if_neg (asymm h), if_pos h]
    push_cast
    ring
end Auto
