-- Prove2me | Theorems.hex_26.hex_4c.Thm_Auto_pairingSum_eq_sorted_aux
-- name    : Auto.pairingSum_eq_sorted_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:16:11.167006+00:00
-- url     : https://prove2.me/theorems/264cdf16-b4df-5d48-a7dd-4a50fe9aba0e
-- title:
--   Auto: pairing Sum eq sorted aux
-- statement:
--   Sorting step with the first two entries already ordered, the last two already ordered,
--   and the two heads compared.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L675-L686
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L675-L686

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}

theorem Auto.pairingSum_eq_sorted_aux {N : ℕ} (f : Fin N → α → ℂ) {i j k l : Fin N}
    (hij : i < j) (hkl : k < l) (hik : i < k) (hjk : j ≠ k) (hjl : j ≠ l) :
    ∃ a b c d : Fin N, a < b ∧ b < c ∧ c < d ∧
      ∀ x : α, pairingSum f i j k l x = pairingSum f a b c d x := by sorry
