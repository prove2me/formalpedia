-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_catalan_pow2_plus_one_square
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:22:16.224336+00:00
-- url     : https://prove2.me/submissions/f11599e0-78d8-414e-8455-2384eacda751

import Mathlib
theorem solution (k a : Nat) (hk : 1 ≤ k) (hsq : 2 ^ k + 1 = a * a) :
    k = 3 ∧ a = 3 := by
  have h : 2 ^ k = (a - 1) * (a + 1) := by
    have : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · simp at hsq
      · exact h
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  have h1 : (a - 1) ∣ 2 ^ k := ⟨a + 1, h⟩
  have h2 : (a + 1) ∣ 2 ^ k := ⟨a - 1, by rw [h]; ring⟩
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h2
  have ha : 2 ≤ a := by
    by_contra hh
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> simp at hsq <;> omega
  have hij : i < j := by
    have : 2 ^ i < 2 ^ j := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have hdiff : 2 ^ j - 2 ^ i = 2 := by omega
  have hi1 : i ≤ 1 := by
    by_contra hh
    push_neg at hh
    have h4 : 4 ∣ 2 ^ i := by
      have : 2 ^ 2 ∣ 2 ^ i := Nat.pow_dvd_pow 2 hh
      simpa using this
    have h5 : 4 ∣ 2 ^ j := by
      have : 2 ^ 2 ∣ 2 ^ j := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    omega
  interval_cases i
  · have : 2 ^ j = 3 := by omega
    have : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
    omega
  · have : 2 ^ j = 4 := by omega
    have hj2 : j = 2 := by
      have : (2:ℕ) ^ j = 2 ^ 2 := by omega
      exact Nat.pow_right_injective (le_refl 2) this
    subst hj2
    have : a = 3 := by omega
    subst this
    refine ⟨?_, rfl⟩
    have : (2:ℕ) ^ k = 2 ^ 3 := by omega
    exact Nat.pow_right_injective (le_refl 2) this
