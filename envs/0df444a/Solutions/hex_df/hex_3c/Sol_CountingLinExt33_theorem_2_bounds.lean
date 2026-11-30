-- Prove2me | solution 1 for CountingLinExt33.theorem_2_bounds
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T04:08:24.415423+00:00
-- url     : https://prove2.me/submissions/4f32a65b-93e7-4a3d-a722-756c7c8ac51e

import Mathlib

theorem solution :
    2 * (3 / 4 : ℝ) ^ (0.198 : ℝ) < 1.8899 ∧
    (500 / 401 : ℝ) * (802 / 99 : ℝ) ^ (0.198 : ℝ) < 1.8899 ∧
    (∀ n k : ℕ, (0.198 : ℝ) * n ≤ k →
      (2 : ℝ) ^ n * (3 / 4 : ℝ) ^ k ≤ (2 * (3 / 4 : ℝ) ^ (0.198 : ℝ)) ^ n) ∧
    (∀ n k : ℕ, (k : ℝ) < 0.198 * n →
      (2 : ℝ) ^ k * (Nat.choose n k : ℝ) ≤
        ((500 / 401 : ℝ) * (802 / 99 : ℝ) ^ (0.198 : ℝ)) ^ n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (3 / 4 : ℝ) ^ (0.198 : ℝ) ≤ (3 / 4 : ℝ) ^ (13 / 66 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h2 : (3 / 4 : ℝ) ^ (13 / 66 : ℝ) < 1.8899 / 2 := by
      refine lt_of_pow_lt_pow_left₀ 66 (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  · have h1 : (802 / 99 : ℝ) ^ (0.198 : ℝ) ≤ (802 / 99 : ℝ) ^ (20 / 101 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h2 : (802 / 99 : ℝ) ^ (20 / 101 : ℝ) < 1.8899 * 401 / 500 := by
      refine lt_of_pow_lt_pow_left₀ 101 (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  · intro n k hk
    have h1 : (3 / 4 : ℝ) ^ k ≤ ((3 / 4 : ℝ) ^ (0.198 : ℝ)) ^ n := by
      calc (3 / 4 : ℝ) ^ k
          = (3 / 4 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (3 / 4 : ℝ) ^ ((0.198 : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk
        _ = ((3 / 4 : ℝ) ^ (0.198 : ℝ)) ^ (n : ℝ) := Real.rpow_mul (by norm_num) _ _
        _ = ((3 / 4 : ℝ) ^ (0.198 : ℝ)) ^ n := Real.rpow_natCast _ _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · intro n k hk
    by_cases hkn : n < k
    · rw [Nat.choose_eq_zero_of_lt hkn]
      simp only [Nat.cast_zero, mul_zero]
      positivity
    · have hle : k ≤ n := Nat.le_of_not_lt hkn
      have hbin : (99 / 401 : ℝ) ^ k * (Nat.choose n k : ℝ) ≤ (500 / 401 : ℝ) ^ n := by
        have hpow : (500 / 401 : ℝ) ^ n = (99 / 401 + 1 : ℝ) ^ n := by norm_num
        rw [hpow, add_pow]
        have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hsingle : (99 / 401 : ℝ) ^ k * 1 ^ (n - k) * Nat.choose n k ≤
            ∑ j ∈ Finset.range (n + 1), (99 / 401 : ℝ) ^ j * 1 ^ (n - j) * Nat.choose n j :=
          Finset.single_le_sum
            (f := fun j => (99 / 401 : ℝ) ^ j * 1 ^ (n - j) * Nat.choose n j)
            (fun j _ => by positivity) hmem
        simpa using hsingle
      have hmul : (802 / 99 : ℝ) ^ k * ((99 / 401 : ℝ) ^ k * (Nat.choose n k : ℝ)) ≤
          (802 / 99 : ℝ) ^ k * (500 / 401 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hbin (by positivity)
      have hlhs : (802 / 99 : ℝ) ^ k * ((99 / 401 : ℝ) ^ k * (Nat.choose n k : ℝ)) =
          (2 : ℝ) ^ k * (Nat.choose n k : ℝ) := by
        rw [← mul_assoc, ← mul_pow]
        have hprod : (802 / 99 : ℝ) * (99 / 401 : ℝ) = 2 := by norm_num
        rw [hprod]
      have hrhs : (802 / 99 : ℝ) ^ k ≤ ((802 / 99 : ℝ) ^ (0.198 : ℝ)) ^ n := by
        calc (802 / 99 : ℝ) ^ k
            = (802 / 99 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (802 / 99 : ℝ) ^ ((0.198 : ℝ) * (n : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hk.le
          _ = ((802 / 99 : ℝ) ^ (0.198 : ℝ)) ^ (n : ℝ) := Real.rpow_mul (by norm_num) _ _
          _ = ((802 / 99 : ℝ) ^ (0.198 : ℝ)) ^ n := Real.rpow_natCast _ _
      calc (2 : ℝ) ^ k * (Nat.choose n k : ℝ)
          ≤ (802 / 99 : ℝ) ^ k * (500 / 401 : ℝ) ^ n := by linarith
        _ = (500 / 401 : ℝ) ^ n * (802 / 99 : ℝ) ^ k := mul_comm _ _
        _ ≤ (500 / 401 : ℝ) ^ n * ((802 / 99 : ℝ) ^ (0.198 : ℝ)) ^ n :=
            mul_le_mul_of_nonneg_left hrhs (by positivity)
        _ = ((500 / 401 : ℝ) * (802 / 99 : ℝ) ^ (0.198 : ℝ)) ^ n := (mul_pow _ _ _).symm
