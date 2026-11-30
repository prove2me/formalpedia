-- Prove2me | solution 1 for CountingLinExt33.six_fifths_bound
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T04:08:22.649757+00:00
-- url     : https://prove2.me/submissions/10a4f2a6-69d3-4733-8edf-e94185a9416f

import Mathlib

theorem solution (b r : ℕ) :
    ((Nat.choose (b + r) r : ℝ) / 5 ^ r ≤ (6 / 5 : ℝ) ^ (b + r)) ∧
    (5 * r ≤ b →
      (2 : ℝ) ^ r * (Nat.choose (b + r) r : ℝ) ≤ 10 ^ r * (6 / 5 : ℝ) ^ (b + r) ∧
      (10 : ℝ) ^ r * (6 / 5 : ℝ) ^ (b + r) ≤ (10 * (6 / 5 : ℝ) ^ 6) ^ (((b + r : ℕ) : ℝ) / 6) ∧
      (10 * (6 / 5 : ℝ) ^ 6) ^ (((b + r : ℕ) : ℝ) / 6) ≤ (33 : ℝ) ^ (((b + r : ℕ) : ℝ) / 6)) := by
  have h1 : (Nat.choose (b + r) r : ℝ) / 5 ^ r ≤ (6 / 5 : ℝ) ^ (b + r) := by
    have hpow : (6 / 5 : ℝ) ^ (b + r) = (1 / 5 + 1 : ℝ) ^ (b + r) := by norm_num
    rw [hpow, add_pow]
    have hmem : r ∈ Finset.range (b + r + 1) := Finset.mem_range.mpr (by omega)
    have hle : (1 / 5 : ℝ) ^ r * 1 ^ (b + r - r) * Nat.choose (b + r) r ≤
        ∑ k ∈ Finset.range (b + r + 1), (1 / 5 : ℝ) ^ k * 1 ^ (b + r - k) * Nat.choose (b + r) k :=
      Finset.single_le_sum
        (f := fun k => (1 / 5 : ℝ) ^ k * 1 ^ (b + r - k) * Nat.choose (b + r) k)
        (fun k _ => by positivity) hmem
    simpa [div_eq_mul_inv, mul_comm] using hle
  refine ⟨h1, fun hbr => ⟨?_, ?_, ?_⟩⟩
  · have hmul : (10 : ℝ) ^ r * ((Nat.choose (b + r) r : ℝ) / 5 ^ r) ≤
        (10 : ℝ) ^ r * (6 / 5 : ℝ) ^ (b + r) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have heq : (10 : ℝ) ^ r * ((Nat.choose (b + r) r : ℝ) / 5 ^ r) =
        (2 : ℝ) ^ r * (Nat.choose (b + r) r : ℝ) := by
      have h10 : (10 : ℝ) ^ r = (2 : ℝ) ^ r * (5 : ℝ) ^ r := by
        rw [← mul_pow]; norm_num
      rw [h10]
      field_simp
    linarith
  · refine le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (by positivity) ?_
    have hlhs : ((10 : ℝ) ^ r * (6 / 5 : ℝ) ^ (b + r)) ^ 6 =
        (10 : ℝ) ^ (6 * r) * (6 / 5 : ℝ) ^ (6 * (b + r)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r 6, mul_comm (b + r) 6]
    have hrhs : ((10 * (6 / 5 : ℝ) ^ 6) ^ (((b + r : ℕ) : ℝ) / 6)) ^ 6 =
        (10 : ℝ) ^ (b + r) * (6 / 5 : ℝ) ^ (6 * (b + r)) := by
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity),
        show (((b + r : ℕ) : ℝ) / 6) * ((6 : ℕ) : ℝ) = ((b + r : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, mul_pow, ← pow_mul]
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by omega)) (by positivity)
  · exact Real.rpow_le_rpow (by positivity) (by norm_num) (by positivity)
