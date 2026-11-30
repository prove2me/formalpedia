-- Prove2me | solution 1 for Auto.distSum_eq_nested
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:13:47.126536+00:00
-- url     : https://prove2.me/submissions/8dc0febf-9da5-41bf-948c-e4afd59c1735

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
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    distSum f x = ∑ i, ∑ j, symForm f i j x *
      ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j),
        ∑ l ∈ Finset.univ.filter (fun l ↦ l ≠ i ∧ l ≠ j), symForm f k l x := by
  unfold distSum
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne i j with hij | hij
  · subst hij
    simp only [symForm_self, zero_mul]
    refine (Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_).trans rfl
    exact if_neg fun h ↦ h.1 rfl
  · rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ≠ i ∧ k ≠ j
    · rw [if_pos hk, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : l ≠ i ∧ l ≠ j
      · rw [if_pos hl]
        by_cases hkl : k = l
        · subst hkl
          rw [if_neg fun h ↦ h.2.2.2.2.2 rfl, symForm_self, mul_zero]
        · rw [if_pos ⟨hij, hk.1.symm, hl.1.symm, hk.2.symm, hl.2.symm, hkl⟩]
      · rw [if_neg hl, mul_zero, if_neg]
        intro h
        exact hl ⟨h.2.2.1.symm, h.2.2.2.2.1.symm⟩
    · rw [if_neg hk, mul_zero]
      refine Finset.sum_eq_zero fun l _ ↦ if_neg fun h ↦ hk ⟨h.2.1.symm, h.2.2.2.1.symm⟩
end Auto
