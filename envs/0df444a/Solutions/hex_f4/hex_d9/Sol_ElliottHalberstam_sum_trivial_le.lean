-- Prove2me | solution 1 for ElliottHalberstam.sum_trivial_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:21:06.526911+00:00
-- url     : https://prove2.me/submissions/100933ea-5971-487e-8c91-5fd2a589da39

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation
import Theorems.hex_95.hex_17.Thm_ElliottHalberstam_sum_inv_totient_le
import Theorems.hex_b3.hex_cd.Thm_ElliottHalberstam_natLog_le

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {n N Q : ℕ} (hN : 1 ≤ N) (hQ : Q ≤ N + 1) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 2 + Real.log N) :
    ∑ q ∈ Icc 1 Q, (c * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹) ≤
      5 * (2 + Real.log N) ^ 3 * (n + Q) := by
  set ℓ : ℝ := 2 + Real.log N with hℓ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hℓ2 : 2 ≤ ℓ := by rw [hℓ]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hQN : (Q : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hQ
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 1 + Real.log N := by
    have h2 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * N) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at h2
    have := Real.log_two_lt_d9
    linarith
  have hlogQ : Real.log Q ≤ 1 + Real.log N := by
    rcases Nat.eq_zero_or_pos Q with h0 | hpos
    · rw [h0]; simp; linarith
    · exact (Real.log_le_log (by exact_mod_cast hpos) hQN).trans hlogN1
  have hharm : ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ ≤ ℓ := by
    have h := harmonic_le_one_add_log Q
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    rw [hℓ]; linarith
  have hlog2Q : (Nat.log 2 Q : ℝ) + 1 ≤ 2 * ℓ := by
    have := natLog_le (X := Q) (x := (N : ℝ) + 1) (by linarith) hQN
    rw [hℓ]; linarith
  have htot : ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ ≤ 2 * ℓ * ℓ := by
    refine (sum_inv_totient_le Q).trans ?_
    have h1 : 1 + Real.log Q ≤ ℓ := by rw [hℓ]; linarith
    have h0 : 0 ≤ 1 + Real.log Q := by
      have := Real.log_natCast_nonneg Q; linarith
    exact mul_le_mul hlog2Q h1 h0 (by linarith)
  have hsum : ∑ q ∈ Icc 1 Q, (c * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹) =
      c * (n * ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ + Q) +
        2 * n * ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ := by
    simp only [div_eq_mul_inv]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum]
    simp
  rw [hsum]
  have hℓsq : ℓ ^ 2 ≤ ℓ ^ 3 := by nlinarith [sq_nonneg ℓ]
  have hℓ1 : ℓ ≤ ℓ ^ 3 := by nlinarith [sq_nonneg ℓ]
  calc c * (n * ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ + Q) + 2 * n * ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹
      ≤ ℓ * (n * ℓ + Q) + 2 * n * (2 * ℓ * ℓ) := by
        have : 0 ≤ ∑ q ∈ Icc 1 Q, ((q : ℝ))⁻¹ := sum_nonneg fun _ _ ↦ by positivity
        gcongr
    _ = 5 * n * ℓ ^ 2 + ℓ * Q := by ring
    _ ≤ 5 * n * ℓ ^ 3 + 5 * ℓ ^ 3 * Q := by
        have : ℓ * Q ≤ 5 * ℓ ^ 3 * Q := by nlinarith
        have : 5 * n * ℓ ^ 2 ≤ 5 * n * ℓ ^ 3 := by gcongr
        linarith
    _ = 5 * ℓ ^ 3 * (n + Q) := by ring
