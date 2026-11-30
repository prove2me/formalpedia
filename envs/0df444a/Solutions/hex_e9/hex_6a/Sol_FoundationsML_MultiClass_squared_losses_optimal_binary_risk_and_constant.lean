-- Prove2me | solution 1 for FoundationsML.MultiClass.squared_losses_optimal_binary_risk_and_constant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:45:39.823034+00:00
-- url     : https://prove2.me/submissions/cf642cc7-31d0-4763-8a79-a7d1625b4840

import Mathlib

theorem solution (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsLeast (Set.range fun f : ℝ => q * (1 - f) ^ 2 + (1 - q) * (1 + f) ^ 2) (4 * q * (1 - q)) ∧
    IsLeast (Set.range fun f : ℝ => q * (max (1 - f) 0) ^ 2 + (1 - q) * (max (1 + f) 0) ^ 2)
      (4 * q * (1 - q)) ∧
    (∀ r r' : ℝ, (r - r') ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 *
      (2 * (4 * ((r + r') / 2) * (1 - (r + r') / 2)) - 4 * r * (1 - r) - 4 * r' * (1 - r'))) := by
  refine ⟨⟨⟨2 * q - 1, by ring⟩, ?_⟩, ⟨⟨2 * q - 1, ?_⟩, ?_⟩, fun r r' => ?_⟩
  · rintro _ ⟨f, rfl⟩
    nlinarith [sq_nonneg (f - (2 * q - 1))]
  · simp only
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rintro _ ⟨f, rfl⟩
    simp only
    rcases le_or_gt f 1 with h1 | h1
    · rcases le_or_gt (-1) f with h2 | h2
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        nlinarith [sq_nonneg (f - (2 * q - 1))]
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
        have h4 : 4 ≤ (1 - f) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h4 hq0, sq_nonneg q]
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      have h4 : 4 ≤ (1 + f) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0:ℝ) ≤ 1 - q), sq_nonneg (1 - q)]
  · rw [div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (r - r')]
