-- Prove2me | solution 1 for MMSImpossibility.Goods.numeric_estimate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:58:28.292571+00:00
-- url     : https://prove2.me/submissions/a2888f4d-2ac7-479d-98db-eed7f604e397

import Mathlib
import Definitions.hex_4e.hex_1c.Def_MMSImpossibility_Goods_Instance

open MMSImpossibility.Goods in
theorem solution (n : ℕ) (hn : 2 ^ 16 ≤ n) :
    ((kOf n : ℝ) / 24) / (204 * (kOf n : ℝ) ^ 3) = 1 / (4896 * (kOf n : ℝ) ^ 2) ∧
    (kOf n : ℝ) ≤ 9 * Real.logb 2 n ∧
    1 / (396576 * Real.logb 2 n ^ 2) ≤ 1 / (4896 * (kOf n : ℝ) ^ 2) ∧
    1 / (400000 * Real.logb 2 n ^ 2) < 1 / (396576 * Real.logb 2 n ^ 2) := by
  set c := Nat.clog 2 n with hc
  have hk : kOf n = 8 * c := rfl
  have hn1 : 1 < n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- c ≥ 16
  have hc16 : 16 ≤ c := by
    have h : n ≤ 2 ^ c := Nat.le_pow_clog (b := 2) (by norm_num) n
    by_contra hlt
    push Not at hlt
    have : 2 ^ c ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- 2^(c-1) < n
  have hlt : 2 ^ (c - 1) < n := by
    have : 2 ^ (c.pred) < n := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hn1
    simpa [Nat.pred_eq_sub_one] using this
  have hL1 : ((c : ℝ) - 1) < Real.logb 2 n := by
    have h2 : ((2 : ℝ) ^ (c - 1)) < (n : ℝ) := by exact_mod_cast hlt
    have h3 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h3
    have : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this] at h3; linarith
  have hL16 : (16 : ℝ) ≤ Real.logb 2 n := by
    have h2 : ((2 : ℝ) ^ (16 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
    have h3 := (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) hnpos).2 h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h3
    norm_num at h3; linarith
  have hkR : (kOf n : ℝ) = 8 * (c : ℝ) := by rw [hk]; push_cast; ring
  have hcR : (16 : ℝ) ≤ c := by exact_mod_cast hc16
  have hkpos : (0 : ℝ) < kOf n := by rw [hkR]; linarith
  have hk9 : (kOf n : ℝ) ≤ 9 * Real.logb 2 n := by rw [hkR]; linarith
  set L := Real.logb 2 n with hLdef
  have hLpos : 0 < L := by linarith
  refine ⟨?_, hk9, ?_, ?_⟩
  · field_simp; ring
  · apply one_div_le_one_div_of_le (by positivity)
    have h1 : (kOf n : ℝ) ^ 2 ≤ (9 * L) ^ 2 := pow_le_pow_left₀ hkpos.le hk9 2
    nlinarith
  · apply one_div_lt_one_div_of_lt (by positivity)
    have : 0 < L ^ 2 := by positivity
    nlinarith
