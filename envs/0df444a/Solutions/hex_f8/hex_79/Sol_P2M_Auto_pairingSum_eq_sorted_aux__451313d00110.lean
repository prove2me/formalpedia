-- Prove2me | solution 1 for P2M_Auto_pairingSum_eq_sorted_aux__451313d00110
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:20:37.993818+00:00
-- url     : https://prove2.me/submissions/0875fc69-5e1f-4c23-a9de-8d0157beedc9

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_81.hex_d1.Thm_Auto_pairingSum_swapPairs
public import Theorems.hex_26.hex_4c.Thm_Auto_pairingSum_eq_sorted_aux

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) {i j k l : Fin N}
    (hij : i < j) (hkl : k < l) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ∃ a b c d : Fin N, a < b ∧ b < c ∧ c < d ∧
      ∀ x : α, pairingSum f i j k l x = pairingSum f a b c d x := by
  rcases lt_or_gt_of_ne hik with h | h
  · exact pairingSum_eq_sorted_aux f hij hkl h hjk hjl
  · obtain ⟨a, b, c, d, h1, h2, h3, he⟩ :=
      pairingSum_eq_sorted_aux f hkl hij h hil.symm hjl.symm
    exact ⟨a, b, c, d, h1, h2, h3, fun x ↦ by
      rw [pairingSum_swapPairs f i j k l x]; exact he x⟩
end Auto
