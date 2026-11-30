-- Prove2me | solution 1 for LefebvreVariations.erdos_woods_two_fails
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-27T14:52:43.608478+00:00
-- url     : https://prove2.me/submissions/54714cac-f456-43b3-be18-c9c49ba47f8d

import Mathlib.Data.Nat.Prime.Basic

theorem solution :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      (∀ i : Fin 2, ∀ p : ℕ, Nat.Prime p → (p ∣ a + (i : ℕ) ↔ p ∣ b + (i : ℕ))) ∧
      a ≠ b := by
  refine ⟨2, 8, by decide, by decide, ?_, by decide⟩
  intro i p hp
  have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
  rcases hi with hi | hi
  · rw [hi]
    change p ∣ 2 ↔ p ∣ 2 ^ 3
    exact ⟨fun h => dvd_trans h (by decide), hp.dvd_of_dvd_pow⟩
  · rw [hi]
    change p ∣ 3 ↔ p ∣ 3 ^ 2
    exact ⟨fun h => dvd_trans h (by decide), hp.dvd_of_dvd_pow⟩
