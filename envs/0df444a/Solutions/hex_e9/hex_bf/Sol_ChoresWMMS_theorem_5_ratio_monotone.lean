-- Prove2me | solution 1 for ChoresWMMS.theorem_5_ratio_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:04:39.706494+00:00
-- url     : https://prove2.me/submissions/2dd4a70e-0d27-442e-bcd8-8afe30d3c19f

import Mathlib

namespace ChoresWMMS
namespace T5M

theorem alpha_eq (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n) = 1 / 2 + Real.sqrt (5 / 4 - 1 / n) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 5 * (n : ℝ) ^ 2 - 4 * n = (2 * n) ^ 2 * (5 / 4 - 1 / n) := by
    field_simp; ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp

theorem inner_nonneg (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) ≤ 5 / 4 - 1 / n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
  linarith

end T5M
end ChoresWMMS

open ChoresWMMS.T5M in
theorem solution :
    (∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n) =
        1 / 2 + Real.sqrt (5 / 4 - 1 / n)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n) <
        (((n + 1 : ℕ) : ℝ) + Real.sqrt (5 * ((n + 1 : ℕ) : ℝ) ^ 2 - 4 * ((n + 1 : ℕ) : ℝ))) /
          (2 * ((n + 1 : ℕ) : ℝ))) ∧
    (∀ n : ℕ, 2 ≤ n →
      1 < ((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n) ∧
      ((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n) < (1 + Real.sqrt 5) / 2 ∧
      (1 + Real.sqrt 5) / 2 < 2) := by
  refine ⟨alpha_eq, ?_, ?_⟩
  · intro n hn
    rw [alpha_eq n hn, alpha_eq (n + 1) (by omega)]
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlt : 1 / ((n + 1 : ℕ) : ℝ) < 1 / (n : ℝ) := by
      apply one_div_lt_one_div_of_lt hpos; push_cast; linarith
    have := Real.sqrt_lt_sqrt (inner_nonneg n hn) (by linarith : 5 / 4 - 1 / (n : ℝ) < 5 / 4 - 1 / ((n + 1 : ℕ) : ℝ))
    linarith
  · intro n hn
    rw [alpha_eq n (by omega)]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hinv : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    have hinvpos : 0 < 1 / (n : ℝ) := by positivity
    have s5 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    refine ⟨?_, ?_, by linarith⟩
    · have : (1 / 2 : ℝ) < Real.sqrt (5 / 4 - 1 / n) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      linarith
    · have h1 : Real.sqrt (5 / 4 - 1 / (n : ℝ)) < Real.sqrt (5 / 4) :=
        Real.sqrt_lt_sqrt (inner_nonneg n (by omega)) (by linarith)
      have h2 : Real.sqrt (5 / 4 : ℝ) = Real.sqrt 5 / 2 := by
        rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
