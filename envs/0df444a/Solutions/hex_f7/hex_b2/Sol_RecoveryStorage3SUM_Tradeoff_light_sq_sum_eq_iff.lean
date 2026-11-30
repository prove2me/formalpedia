-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.light_sq_sum_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:05:56.324712+00:00
-- url     : https://prove2.me/submissions/830b4869-8ab7-41c5-9a83-419b7d32b370

import Mathlib

set_option autoImplicit false

theorem solution (A B U : Finset ℤ) (M : ℕ)
    (hM : ∀ s ∈ U, (A.filter (fun a => s - a ∈ B)).card ≤ M) :
    ∑ s ∈ U, (A.filter (fun a => s - a ∈ B)).card ^ 2 =
        M * ∑ s ∈ U, (A.filter (fun a => s - a ∈ B)).card ↔
      ∀ s ∈ U, (A.filter (fun a => s - a ∈ B)).card = 0 ∨
        (A.filter (fun a => s - a ∈ B)).card = M := by
  have key : ∀ f : ℤ → ℕ, (∀ s ∈ U, f s ≤ M) →
      (∑ s ∈ U, f s ^ 2 = M * ∑ s ∈ U, f s ↔ ∀ s ∈ U, f s = 0 ∨ f s = M) := by
    intro f hf
    have hsplit : M * ∑ s ∈ U, f s = ∑ s ∈ U, f s ^ 2 + ∑ s ∈ U, f s * (M - f s) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have h := hf s hs
      have : f s * (M - f s) = f s * M - f s * f s := Nat.mul_sub _ _ _
      have h2 : f s * f s ≤ f s * M := Nat.mul_le_mul_left _ h
      rw [this, sq, mul_comm M]; omega
    rw [hsplit]
    constructor
    · intro h s hs
      have hz : ∑ s ∈ U, f s * (M - f s) = 0 := by omega
      have := (Finset.sum_eq_zero_iff.mp hz) s hs
      rcases Nat.mul_eq_zero.mp this with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (le_antisymm (hf s hs) (by omega))
    · intro h
      have hz : ∑ s ∈ U, f s * (M - f s) = 0 := by
        refine Finset.sum_eq_zero (fun s hs => ?_)
        rcases h s hs with h0 | h0
        · simp [h0]
        · simp [h0]
      omega
  exact key (fun s => (A.filter (fun a => s - a ∈ B)).card) hM
