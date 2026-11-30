-- Prove2me | solution 1 for Auto.conj_eZ_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:49:55.578132+00:00
-- url     : https://prove2.me/submissions/f0fa10a6-8736-400e-aad9-ad796a842230

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_0f.hex_87.Thm_Auto_eZ_add
public import Theorems.hex_b5.hex_64.Thm_Auto_conj_eZ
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
namespace Auto
theorem _root_.solution (k : ℤ) (θ : ℝ) : conj (eZ k θ) * eZ k θ = 1 := by
  rw [conj_eZ, ← eZ_add, neg_add_cancel]
  simp [eZ, e]
end Auto
