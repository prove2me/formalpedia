-- Prove2me | solution 1 for Auto.sum_filter_ne_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:07:01.88833+00:00
-- url     : https://prove2.me/submissions/8d6f46f1-4b2d-4942-9bf7-edbf6a0f94f8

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
theorem _root_.solution {N : ℕ} {β : Type*} [AddCommGroup β] (F : Fin N → β)
    {i j : Fin N} (hij : i ≠ j) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), F k = (∑ k, F k) - F i - F j := by
  have hset : Finset.univ.filter (fun k : Fin N ↦ k ≠ i ∧ k ≠ j) = Finset.univ \ {i, j} := by
    ext k; simp
  rw [hset, Finset.sum_sdiff_eq_sub (Finset.subset_univ _), Finset.sum_pair hij]
  abel
end Auto
