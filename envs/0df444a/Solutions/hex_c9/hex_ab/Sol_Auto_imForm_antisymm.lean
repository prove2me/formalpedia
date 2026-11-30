-- Prove2me | solution 1 for Auto.imForm_antisymm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:59:38.542133+00:00
-- url     : https://prove2.me/submissions/2b62e816-9fa4-4974-99ae-3887431eba72

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
attribute [local simp] Auto.e_zero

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
    imForm f j i x = -imForm f i j x := by
  unfold imForm
  rw [show f j x * conj (f i x) = conj (f i x * conj (f j x)) by
    simp only [map_mul, Complex.conj_conj]; ring, Complex.conj_im]
end Auto
