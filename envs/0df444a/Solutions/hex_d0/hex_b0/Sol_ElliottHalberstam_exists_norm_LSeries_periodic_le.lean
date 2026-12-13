-- Prove2me | solution 1 for ElliottHalberstam.exists_norm_LSeries_periodic_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:21:06.468653+00:00
-- url     : https://prove2.me/submissions/fc66d0ae-1fd8-49be-bae3-0b682c06c4c6

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow
import Theorems.hex_2b.hex_db.Thm_ElliottHalberstam_norm_sum_tail_le

section
open Finset

namespace ElliottHalberstam

section Periodic

variable {q : ℕ} [NeZero q]

end Periodic

theorem norm_logPowCpow (j : ℕ) (s : ℂ) {u : ℝ} (hu : 1 ≤ u) :
    ‖logPowCpow j s u‖ = Real.log u ^ j * u ^ (-s.re) := by
  have hu0 : 0 < u := by linarith
  rw [logPowCpow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hu), Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.neg_re]

theorem exists_pow_log_le_sqrt (j : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ j ≤ K * √x := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨1, le_rfl, fun x hx ↦ ?_⟩
    rw [pow_zero, one_mul]; exact Real.one_le_sqrt.2 hx
  · obtain ⟨K, hK, hKb⟩ := exists_polylog_le_rpow (B := (j : ℝ)) (δ := 1 / 2)
      (by exact_mod_cast hj) (by norm_num)
    refine ⟨max K 1, le_max_right _ _, fun x hx ↦ ?_⟩
    have h := hKb x hx
    rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

section Main

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem term_periodic_eq (f : ZMod q → ℂ) (j : ℕ) (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    LSeries.term (fun n ↦ f (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s n
      = f (n : ZMod q) * logPowCpow j s n := by
  rw [LSeries.term_def, if_neg hn, logPowCpow, Complex.ofReal_natCast, Complex.cpow_neg,
    div_eq_mul_inv, mul_assoc]

end Main

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℂ), ∑ i, f i = 0 → (∀ i, ‖f i‖ ≤ 1) →
      ∀ s : ℂ, 1 ≤ s.re →
      ‖LSeries (fun n ↦ f (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖
        ≤ C * (1 + Real.log (q * (j + ‖s‖))) ^ (j + 1) := by
  obtain ⟨K, hK1, hK⟩ := exists_pow_log_le_sqrt j
  have hK0 : 0 ≤ K := by linarith
  refine ⟨6 ^ (j + 1) + 2 * K, by positivity, fun q _ f h0 h1 s hs ↦ ?_⟩
  set F : ℕ → ℂ := fun n ↦ f (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j with hF
  set D : ℝ := j + ‖s‖ with hD
  have hs1 : 1 ≤ ‖s‖ := hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hD1 : 1 ≤ D := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; rw [hD]; linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hqD : 1 ≤ q * D := by nlinarith
  set N : ℕ := ⌈(2 * q * D) ^ 2⌉₊ with hN
  have hNle : (2 * q * D) ^ 2 ≤ N := Nat.le_ceil _
  have hNlt : (N : ℝ) < (2 * q * D) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN1' : (1 : ℝ) ≤ N := by nlinarith
  have hN1 : 1 ≤ N := by exact_mod_cast hN1'
  have hsqrt : 2 * q * D ≤ √(N : ℝ) := Real.le_sqrt_of_sq_le hNle
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
  set L : ℝ := 1 + Real.log (N + 1) with hL
  have hL1 : 1 ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N + 1 by linarith); rw [hL]; linarith
  set T : ℝ := 1 + Real.log (q * D) with hT
  have hT1 : 1 ≤ T := by have := Real.log_nonneg hqD; rw [hT]; linarith
  -- the terms up to `N`
  have hhead : ∑ n ∈ range (N + 1), ‖LSeries.term F s n‖ ≤ L ^ (j + 1) := by
    rw [sum_range_succ', LSeries.term_zero, norm_zero, add_zero]
    calc ∑ i ∈ range N, ‖LSeries.term F s (i + 1)‖
        ≤ ∑ i ∈ range N, L ^ j * ((i : ℝ) + 1)⁻¹ := by
          refine sum_le_sum fun i hi ↦ ?_
          have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ i + 1)
          have hiN : ((i + 1 : ℕ) : ℝ) ≤ N + 1 := by
            have := mem_range.1 hi
            exact_mod_cast (by omega : i + 1 ≤ N + 1)
          rw [hF, term_periodic_eq f j s (Nat.succ_ne_zero i), norm_mul,
            norm_logPowCpow j s hi1]
          have hlog : Real.log ((i + 1 : ℕ) : ℝ) ≤ L := by
            have := Real.log_le_log (by linarith) hiN
            rw [hL]; linarith
          have hpow : Real.log ((i + 1 : ℕ) : ℝ) ^ j ≤ L ^ j :=
            pow_le_pow_left₀ (Real.log_nonneg hi1) hlog j
          have hrp : ((i + 1 : ℕ) : ℝ) ^ (-s.re) ≤ ((i : ℝ) + 1)⁻¹ := by
            rw [← Real.rpow_neg_one, Nat.cast_add, Nat.cast_one]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hi1) (by linarith)
          calc ‖f ((i + 1 : ℕ) : ZMod q)‖ * (Real.log ((i + 1 : ℕ) : ℝ) ^ j
                * ((i + 1 : ℕ) : ℝ) ^ (-s.re))
              ≤ 1 * (L ^ j * ((i : ℝ) + 1)⁻¹) :=
                mul_le_mul (h1 _) (mul_le_mul hpow hrp (Real.rpow_nonneg (by linarith) _)
                  (by positivity)) (by positivity) zero_le_one
            _ = L ^ j * ((i : ℝ) + 1)⁻¹ := one_mul _
      _ = L ^ j * (harmonic N : ℝ) := by
          rw [← mul_sum]; simp [harmonic]
      _ ≤ L ^ j * L := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h := harmonic_le_one_add_log N
          have h2 : Real.log N ≤ Real.log (N + 1) := Real.log_le_log (by linarith) (by linarith)
          rw [hL]; linarith
      _ = L ^ (j + 1) := (pow_succ L j).symm
  -- all partial sums
  have hpart : ∀ M, ‖∑ n ∈ range M, LSeries.term F s n‖ ≤ L ^ (j + 1) + 2 * K := by
    intro M
    by_cases hM : M ≤ N + 1
    · calc ‖∑ n ∈ range M, LSeries.term F s n‖ ≤ ∑ n ∈ range M, ‖LSeries.term F s n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ range (N + 1), ‖LSeries.term F s n‖ :=
            sum_le_sum_of_subset_of_nonneg (range_mono hM) (fun _ _ _ ↦ norm_nonneg _)
        _ ≤ L ^ (j + 1) + 2 * K := by linarith
    · rw [not_le] at hM
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (N + 1)) hM.le]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← range_eq_Ico]; exact (norm_sum_le _ _).trans hhead
      · have hcongr : ∑ n ∈ Ico (N + 1) M, LSeries.term F s n
            = ∑ n ∈ Ico (N + 1) M, f (n : ZMod q) * logPowCpow j s n :=
          sum_congr rfl fun n hn ↦ by
            have := (mem_Ico.1 hn).1
            rw [hF, term_periodic_eq f j s (by omega)]
        rw [hcongr]
        refine (norm_sum_tail_le f h0 h1 j hs hK0 hK hN1 hM.le).trans ?_
        rw [← hD, ← mul_div_assoc, div_le_iff₀ hsN]
        nlinarith [mul_le_mul_of_nonneg_left hsqrt hK0]
  have hfinal : L ^ (j + 1) + 2 * K ≤ (6 ^ (j + 1) + 2 * K) * T ^ (j + 1) := by
    have hlog6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
    have hLT : L ≤ 6 * T := by
      have h1 : (N : ℝ) + 1 ≤ 6 * (q * D) ^ 2 := by nlinarith
      have h2 : Real.log (N + 1) ≤ Real.log (6 * (q * D) ^ 2) :=
        Real.log_le_log (by linarith) h1
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
      have h3 := Real.log_nonneg hqD
      push_cast at h2
      rw [hL, hT]; linarith
    have hT' : 1 ≤ T ^ (j + 1) := one_le_pow₀ hT1
    calc L ^ (j + 1) + 2 * K ≤ (6 * T) ^ (j + 1) + 2 * K * T ^ (j + 1) := by
          have := pow_le_pow_left₀ (by linarith) hLT (j + 1)
          nlinarith
      _ = (6 ^ (j + 1) + 2 * K) * T ^ (j + 1) := by rw [mul_pow]; ring
  refine le_trans ?_ hfinal
  by_cases hsum : Summable (LSeries.term F s)
  · exact le_of_tendsto' hsum.hasSum.tendsto_sum_nat.norm hpart
  · rw [LSeries, tsum_eq_zero_of_not_summable hsum, norm_zero]; positivity
