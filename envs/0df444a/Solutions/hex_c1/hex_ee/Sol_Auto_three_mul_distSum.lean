-- Prove2me | solution 1 for Auto.three_mul_distSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:30:42.952817+00:00
-- url     : https://prove2.me/submissions/1ad14886-d2ca-4dfd-b95f-fe6eeb4e9333

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
public import Theorems.hex_20.hex_b4.Thm_P2M_Auto_distSum_eq_pairing__a825fc548363
public import Theorems.hex_bf.hex_46.Thm_P2M_Auto_distSum_eq_pairing__f8b9efea283b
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
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    3 * distSum f x = ∑ i, ∑ j, ∑ k, ∑ l,
      if Distinct4 i j k l then pairingSum f i j k l x else 0 := by
  have h3 : 3 * distSum f x = distSum f x + distSum f x + distSum f x := by ring
  rw [h3]
  nth_rewrite 2 [distSum_eq_pairing₂]
  nth_rewrite 2 [distSum_eq_pairing₃]
  unfold distSum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h : Distinct4 i j k l
  · rw [if_pos h, if_pos h, if_pos h, if_pos h, pairingSum]
  · rw [if_neg h, if_neg h, if_neg h, if_neg h, add_zero, add_zero]
end Auto
