-- Prove2me | solution 1 for Auto.pairingSum_eq_sorted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:27:03.080741+00:00
-- url     : https://prove2.me/submissions/e04de407-71ee-4aba-bd7d-5fcff358ef39

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_63.hex_31.Thm_P2M_Auto_pairingSum_swap___e299df9c24a5
public import Theorems.hex_8a.hex_bc.Thm_P2M_Auto_pairingSum_swap___8ccf8e444902
public import Theorems.hex_f8.hex_79.Thm_P2M_Auto_pairingSum_eq_sorted_aux__451313d00110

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
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∃ a b c d : Fin N, a < b ∧ b < c ∧ c < d ∧
      ∀ x : α, pairingSum f i j k l x = pairingSum f a b c d x := by
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hkl with h2 | h2
  · exact pairingSum_eq_sorted_aux₂ f h1 h2 hik hil hjk hjl
  · obtain ⟨a, b, c, d, e1, e2, e3, he⟩ :=
      pairingSum_eq_sorted_aux₂ f h1 h2 hil hik hjl hjk
    exact ⟨a, b, c, d, e1, e2, e3, fun x ↦ by
      rw [pairingSum_swap₃₄ f i j k l x]; exact he x⟩
  · obtain ⟨a, b, c, d, e1, e2, e3, he⟩ :=
      pairingSum_eq_sorted_aux₂ f h1 h2 hjk hjl hik hil
    exact ⟨a, b, c, d, e1, e2, e3, fun x ↦ by
      rw [pairingSum_swap₁₂ f i j k l x]; exact he x⟩
  · obtain ⟨a, b, c, d, e1, e2, e3, he⟩ :=
      pairingSum_eq_sorted_aux₂ f h1 h2 hjl hjk hil hik
    exact ⟨a, b, c, d, e1, e2, e3, fun x ↦ by
      rw [pairingSum_swap₁₂ f i j k l x, pairingSum_swap₃₄ f j i k l x]; exact he x⟩
end Auto
