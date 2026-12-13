-- Prove2me | solution 1 for ThreePrimes.half_le_sum_sF
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:30:54.872347+00:00
-- url     : https://prove2.me/submissions/346ce28d-59ba-4aa1-b3c3-c9c1e3f8fa3e

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries
import Theorems.hex_99.hex_a3.Thm_ThreePrimes_sum_Icc_sF_eq
import Theorems.hex_be.hex_b7.Thm_ThreePrimes_abs_tail_le
import Theorems.hex_83.hex_bb.Thm_ThreePrimes_one_le_prod_one_add_sF

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

theorem gDiv_apply (N d : ℕ) : gDiv N d = if d ≠ 0 ∧ d ∣ N then (d : ℝ) else 0 := rfl

theorem isMultiplicative_gDiv (N : ℕ) : (gDiv N).IsMultiplicative := by
  refine ⟨by simp [gDiv_apply], fun {m n} hmn ↦ ?_⟩
  simp only [gDiv_apply]
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  by_cases h : m * n ∣ N
  · rw [if_pos ⟨hmn0, h⟩, if_pos ⟨hm, dvd_trans (dvd_mul_right m n) h⟩,
      if_pos ⟨hn, dvd_trans (dvd_mul_left n m) h⟩]
    push_cast; ring
  · rw [if_neg (fun h' ↦ h h'.2)]
    by_cases hmN : m ∣ N
    · by_cases hnN : n ∣ N
      · exact absurd (hmn.mul_dvd_of_dvd_of_dvd hmN hnN) h
      · rw [if_neg (show ¬ (n ≠ 0 ∧ n ∣ N) from fun h' ↦ hnN h'.2)]; ring
    · rw [if_neg (show ¬ (m ≠ 0 ∧ m ∣ N) from fun h' ↦ hmN h'.2)]; ring

theorem invTot3_apply (n : ℕ) : invTot3 n = ((n.totient : ℝ) ^ 3)⁻¹ := rfl

theorem isMultiplicative_invTot3 : invTot3.IsMultiplicative := by
  refine ⟨by simp [invTot3_apply], fun {m n} hmn ↦ ?_⟩
  simp only [invTot3_apply, Nat.totient_mul hmn]
  push_cast
  rw [mul_pow, mul_inv]

theorem isMultiplicative_sF (N : ℕ) : (sF N).IsMultiplicative :=
  (isMultiplicative_moebius.intCast.pmul
    ((isMultiplicative_gDiv N).mul isMultiplicative_moebius.intCast)).pmul
    isMultiplicative_invTot3

theorem prod_one_add_sF_eq (N P : ℕ) :
    ∏ p ∈ primesLE P, (1 + sF N p) =
      ∑ t ∈ (primesLE P).powerset, sF N (∏ p ∈ t, p) := by
  rw [prod_one_add]
  refine sum_congr rfl fun t ht ↦ ?_
  rw [(isMultiplicative_sF N).map_prod_of_prime t fun p hp ↦
    (mem_filter.1 ((mem_powerset.1 ht) hp)).2]

end ThreePrimes
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution {N : ℕ} (hN : Odd N) {P : ℕ} (hP : 256 ≤ P) :
    1 / 2 ≤ ∑ q ∈ Icc 1 P, sF N q := by
  have hprod := one_le_prod_one_add_sF hN (P := P) (by omega)
  rw [prod_one_add_sF_eq, ← sum_filter_add_sum_filter_not _ (fun t ↦ ∏ p ∈ t, p ≤ P),
    ← sum_Icc_sF_eq] at hprod
  have htail := abs_tail_le N P (by omega)
  have hsqrt : (16 : ℝ) ≤ Real.sqrt P := by
    rw [show (16 : ℝ) = Real.sqrt 256 by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hP)
  have h8 : 8 / Real.sqrt P ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have := (abs_le.1 htail).2
  linarith
