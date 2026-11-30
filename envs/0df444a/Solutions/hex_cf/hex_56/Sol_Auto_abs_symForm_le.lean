-- Prove2me | solution 1 for Auto.abs_symForm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:08:17.901169+00:00
-- url     : https://prove2.me/submissions/c7096958-7e1f-4a62-bb37-556bbbde5113

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_89.hex_cf.Thm_Auto_abs_imForm_le

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (i j : Fin N) (x : α) :
    |symForm f i j x| ≤ ‖f i x‖ * ‖f j x‖ := by
  unfold symForm
  split_ifs with h1 h2
  · exact abs_imForm_le f i j x
  · exact (abs_imForm_le f j i x).trans_eq (mul_comm _ _)
  · rw [abs_zero]
    positivity
end Auto
