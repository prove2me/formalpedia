-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.coeff_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:14:46.75729+00:00
-- url     : https://prove2.me/submissions/89b6801c-720f-46c2-81e0-6f2775943bb3

import Mathlib
set_option autoImplicit false
theorem solution (A B : Finset ℤ) (M : ℤ) (hA : ∀ a ∈ A, |a| ≤ M) (hB : ∀ b ∈ B, |b| ≤ M)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ A ×ˢ B) :
    |∑ x ∈ S, (x.1 + x.2)| ≤ (A.card * B.card : ℕ) * (2 * M) ∧
    |∑ x ∈ S, (x.1 + x.2) ^ 2| ≤ (A.card * B.card : ℕ) * (2 * M) ^ 2 := by
  have hcard : (S.card : ℤ) ≤ (A.card * B.card : ℕ) := by
    have := Finset.card_le_card hS
    rw [Finset.card_product] at this
    exact_mod_cast this
  have hterm : ∀ x ∈ S, |x.1 + x.2| ≤ 2 * M := by
    intro x hx
    have hx' := Finset.mem_product.mp (hS hx)
    have h1 := hA _ hx'.1
    have h2 := hB _ hx'.2
    calc |x.1 + x.2| ≤ |x.1| + |x.2| := abs_add_le _ _
      _ ≤ 2 * M := by linarith
  have hM : 0 ≤ 2 * M ∨ S = ∅ := by
    rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · right; exact h
    · left; exact le_trans (abs_nonneg _) (hterm x hx)
  rcases hM with hM | hS0
  · constructor
    · calc |∑ x ∈ S, (x.1 + x.2)| ≤ ∑ x ∈ S, |x.1 + x.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ S, 2 * M := Finset.sum_le_sum hterm
        _ = (S.card : ℤ) * (2 * M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A.card * B.card : ℕ) * (2 * M) := mul_le_mul_of_nonneg_right hcard hM
    · have hsq : ∀ x ∈ S, |(x.1 + x.2) ^ 2| ≤ (2 * M) ^ 2 := by
        intro x hx
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hterm x hx) 2
      calc |∑ x ∈ S, (x.1 + x.2) ^ 2| ≤ ∑ x ∈ S, |(x.1 + x.2) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ S, (2 * M) ^ 2 := Finset.sum_le_sum hsq
        _ = (S.card : ℤ) * (2 * M) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A.card * B.card : ℕ) * (2 * M) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  · subst hS0
    simp only [Finset.sum_empty, abs_zero]
    constructor
    · by_cases h : (A.card * B.card : ℕ) = 0
      · rw [h]; simp
      · -- A, B nonempty, so M ≥ 0
        have hAn : A.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hA0; apply h; simp [hA0]
        obtain ⟨a, ha⟩ := hAn
        have : 0 ≤ M := le_trans (abs_nonneg _) (hA a ha)
        positivity
    · positivity
