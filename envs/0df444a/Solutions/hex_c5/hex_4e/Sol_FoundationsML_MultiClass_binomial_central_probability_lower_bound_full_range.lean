-- Prove2me | solution 1 for FoundationsML.MultiClass.binomial_central_probability_lower_bound_full_range
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:44:47.546037+00:00
-- url     : https://prove2.me/submissions/c3918dba-b49d-41b8-bce7-226ce79c224b

import Mathlib
import Theorems.hex_15.hex_c9.Thm_FoundationsML_MultiClass_binomial_entropy_factor_sharp_bound

open Real Nat

theorem solution : ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 0 < k → k < n →
    c / Real.sqrt n * (2 : ℝ) ^ (-(n : ℝ) * (1 - 2 * (k : ℝ) / n) ^ 2) ≤ (n.choose k : ℝ) / 2 ^ n := by
  obtain ⟨hup, -⟩ := FoundationsML.MultiClass.binomial_entropy_factor_sharp_bound
  set A : ℝ := Real.exp 1 / Real.sqrt 2 with hA
  have hApos : 0 < A := by positivity
  refine ⟨Real.sqrt π / A ^ 2 * Real.sqrt 2, by positivity, fun n k hk hkn => ?_⟩
  set j := n - k with hj
  have hjpos : 0 < j := by omega
  have hnpos : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hj' : (0 : ℝ) < j := by exact_mod_cast hjpos
  have hkj : (k : ℝ) + j = n := by rw [hj, Nat.cast_sub hkn.le]; ring
  -- Stirling form of the factorial
  have hfac : ∀ m : ℕ, 0 < m →
      (m ! : ℝ) = Stirling.stirlingSeq m * Real.sqrt (2 * m) * Real.exp (m * (Real.log m - 1)) := by
    intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have e : ((m : ℝ) / Real.exp 1) ^ m = Real.exp (m * (Real.log m - 1)) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < m / Real.exp 1), ← Real.exp_nat_mul,
        Real.log_div hm'.ne' (Real.exp_pos 1).ne', Real.log_exp]
    rw [← e]
    unfold Stirling.stirlingSeq
    have : 0 < Real.sqrt (2 * m) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
    field_simp
  have hs_lo : ∀ m : ℕ, 0 < m → Real.sqrt π ≤ Stirling.stirlingSeq m :=
    fun m hm => Stirling.sqrt_pi_le_stirlingSeq hm.ne'
  have hs_hi : ∀ m : ℕ, 0 < m → Stirling.stirlingSeq m ≤ A := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le m')
    simpa [Stirling.stirlingSeq_one] using this
  -- the entropy exponent
  set x : ℝ := 1 - 2 * (k : ℝ) / n with hxdef
  have h1x : 1 - x = 2 * k / n := by rw [hxdef]; ring
  have h1x' : 1 + x = 2 * j / n := by rw [hxdef]; field_simp; linarith
  set g : ℝ := (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) with hgdef
  have hg : g ≤ Real.log 4 * x ^ 2 := by
    have hp1 : 0 < 1 - x := by rw [h1x]; positivity
    have hp2 : 0 < 1 + x := by rw [h1x']; positivity
    have hx : |x| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have h := hup x hx
    rw [Real.rpow_def_of_pos hp1, Real.rpow_def_of_pos hp2, ← Real.exp_add,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)] at h
    have := Real.exp_le_exp.1 h
    rw [hgdef]; linarith
  have hgexp : (n : ℝ) / 2 * g =
      n * Real.log 2 + k * Real.log k + j * Real.log j - n * Real.log n := by
    rw [hgdef, h1x, h1x', Real.log_div (by positivity) hn'.ne', Real.log_div (by positivity) hn'.ne',
      Real.log_mul (by norm_num) hk'.ne', Real.log_mul (by norm_num) hj'.ne']
    field_simp
    rw [← hkj]; ring
  set E : ℝ := Real.exp (-((n : ℝ) / 2 * g)) with hE
  have h2n : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.log_exp]
  have hXn : Real.exp (n * (Real.log n - 1)) =
      E * (Real.exp (k * (Real.log k - 1)) * Real.exp (j * (Real.log j - 1)) * 2 ^ n) := by
    rw [h2n, hE, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hgexp]
    congr 1
    rw [← hkj]; ring
  -- the exact factorization
  have hchoose : (n.choose k : ℝ) / 2 ^ n =
      (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq j)) *
        (Real.sqrt (2 * n) / (Real.sqrt (2 * k) * Real.sqrt (2 * j))) * E := by
    rw [Nat.cast_choose ℝ hkn.le, ← hj, hfac n hnpos, hfac k hk, hfac j hjpos, hXn]
    have := Stirling.stirlingSeq'_pos (k - 1)
    have h3 : 0 < Stirling.stirlingSeq k := by
      have := hs_lo k hk; have : 0 < Real.sqrt π := by positivity
      linarith
    have h4 : 0 < Stirling.stirlingSeq j := by
      have := hs_lo j hjpos; have : 0 < Real.sqrt π := by positivity
      linarith
    have : 0 < Real.sqrt (2 * k) := by positivity
    have : 0 < Real.sqrt (2 * j) := by positivity
    field_simp
  rw [hchoose]
  -- lower bounds for each factor
  have hP1 : Real.sqrt π / A ^ 2 ≤ Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq j) := by
    have a := hs_lo n hnpos
    have b := hs_hi k hk
    have c := hs_hi j hjpos
    have b0 : 0 < Stirling.stirlingSeq k := lt_of_lt_of_le (by positivity) (hs_lo k hk)
    have c0 : 0 < Stirling.stirlingSeq j := lt_of_lt_of_le (by positivity) (hs_lo j hjpos)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.sqrt π * (Stirling.stirlingSeq k * Stirling.stirlingSeq j) ≤
        Stirling.stirlingSeq n * (A * A) := by
          apply mul_le_mul a (mul_le_mul b c c0.le hApos.le) (by positivity) (le_trans (Real.sqrt_nonneg _) a)
      _ = _ := by ring
  have hP2 : Real.sqrt 2 / Real.sqrt n ≤ Real.sqrt (2 * n) / (Real.sqrt (2 * k) * Real.sqrt (2 * j)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← Real.sqrt_mul (by norm_num),
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg ((k : ℝ) - j)]
  have hP3 : (2 : ℝ) ^ (-(n : ℝ) * x ^ 2) ≤ E := by
    rw [hE, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; apply Real.exp_le_exp.2
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have : (n : ℝ) / 2 * g ≤ n * (Real.log 2 * x ^ 2) := by
      rw [h4] at hg; nlinarith
    nlinarith
  calc Real.sqrt π / A ^ 2 * Real.sqrt 2 / Real.sqrt n * (2 : ℝ) ^ (-(n : ℝ) * x ^ 2)
      = Real.sqrt π / A ^ 2 * (Real.sqrt 2 / Real.sqrt n) * (2 : ℝ) ^ (-(n : ℝ) * x ^ 2) := by ring
    _ ≤ _ := by
      apply mul_le_mul (mul_le_mul hP1 hP2 (by positivity) (by
        have b0 : 0 < Stirling.stirlingSeq k := lt_of_lt_of_le (by positivity) (hs_lo k hk)
        have c0 : 0 < Stirling.stirlingSeq j := lt_of_lt_of_le (by positivity) (hs_lo j hjpos)
        have a0 : 0 < Stirling.stirlingSeq n := lt_of_lt_of_le (by positivity) (hs_lo n hnpos)
        positivity)) hP3 (by positivity)
      have b0 : 0 < Stirling.stirlingSeq k := lt_of_lt_of_le (by positivity) (hs_lo k hk)
      have c0 : 0 < Stirling.stirlingSeq j := lt_of_lt_of_le (by positivity) (hs_lo j hjpos)
      have a0 : 0 < Stirling.stirlingSeq n := lt_of_lt_of_le (by positivity) (hs_lo n hnpos)
      positivity
