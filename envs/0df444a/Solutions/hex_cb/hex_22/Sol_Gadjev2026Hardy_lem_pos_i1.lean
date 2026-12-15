-- Prove2me | solution 1 for Gadjev2026Hardy.lem_pos_i1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:29:57.261439+00:00
-- url     : https://prove2.me/submissions/9775e254-c547-48dd-aef3-b3494f66f929

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

open Finset Real Filter Gadjev2026Hardy

lemma poly_i1 (q x T L : ℝ) (hq1 : 1 < q) (hq2 : q < 2)
   (hx1 : 1/2 + L*(1-1/q)/2 ≤ x) (hx2 : x ≤ 1 - 1/(2*q)) (hT : T ≤ (5 - 4/q)/3)
   (hL1 : 0.6931471803 < L) (hL2 : L < 0.6931471808) :
   3/32 < (L^2 + 2*q^2) * x + 2/3*(q*x^3) - L^2 - 2*q*(x^2/2 + T*(2/5))
      - (L^2 - q*L + 3/2*q^2) * x^2 / (2*q) := by
  have hq0 : 0 < q := by linarith
  have hx2' : 2*q*x ≤ 2*q - 1 := by
    have := mul_le_mul_of_nonneg_left hx2 (by linarith : (0:ℝ) ≤ 2*q)
    rw [mul_sub, mul_one_div_cancel (by positivity)] at this; linarith
  have hx1' : q + L*(q-1) ≤ 2*q*x := by
    have := mul_le_mul_of_nonneg_left hx1 (by linarith : (0:ℝ) ≤ 2*q)
    have e : 2*q*(1/2 + L*(1-1/q)/2) = q + L*(q-1) := by field_simp
    linarith
  have hT' : 3*q*T ≤ 5*q - 4 := by
    have := mul_le_mul_of_nonneg_left hT (by linarith : (0:ℝ) ≤ 3*q)
    have e : 3*q*((5 - 4/q)/3) = 5*q-4 := by field_simp
    linarith
  rw [← sub_pos]
  have e : (L^2 + 2*q^2) * x + 2/3*(q*x^3) - L^2 - 2*q*(x^2/2 + T*(2/5))
      - (L^2 - q*L + 3/2*q^2) * x^2 / (2*q) - 3/32 =
      (2*q*((L^2 + 2*q^2) * x + 2/3*(q*x^3) - L^2 - 2*q*(x^2/2 + T*(2/5)) - 3/32)
        - (L^2 - q*L + 3/2*q^2) * x^2) / (2*q) := by field_simp; ring
  rw [e]; apply div_pos _ (by positivity)
  have hx0 : 1/2 ≤ x := by
    have : 0 ≤ L*(q-1) := by nlinarith
    nlinarith
  have hqT : q*(3*q*T) ≤ q*(5*q-4) := mul_le_mul_of_nonneg_left hT' hq0.le
  nlinarith [mul_pos (sub_pos.2 hq1) (sub_pos.2 hq2), mul_nonneg (sub_nonneg.2 hx1') (sub_nonneg.2 hx2'),
    mul_nonneg (sub_nonneg.2 hx0) (sub_pos.2 hq1).le, mul_nonneg (sub_nonneg.2 hx2') (sub_pos.2 hq1).le,
    mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx2'), mul_nonneg (sub_nonneg.2 hx1') (sub_pos.2 hq1).le,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx0)) (sub_pos.2 hq1).le,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx0)) (sub_nonneg.2 hx0),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hx0) (sub_nonneg.2 hx2')) (sub_pos.2 hq1).le]

lemma conjExp_bounds {p : ℝ} (hp : 2 < p) : 1 < conjExp p ∧ conjExp p < 2 := by
  unfold conjExp
  constructor
  · rw [one_lt_div (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

lemma term_bound {q k : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hk : 3 ≤ k) :
    1 / k ^ (1 + 2/q) ≤ (1 / (3:ℝ) ^ (2/q - 1)) / k^2 := by
  have hq0 : 0 < q := by linarith
  have he : 0 ≤ 2/q - 1 := by rw [sub_nonneg, le_div_iff₀ hq0]; linarith
  have hk0 : 0 < k := by linarith
  have h1 : k ^ (1 + 2/q) = k^2 * k ^ (2/q - 1) := by
    rw [show (1 + 2/q) = (2:ℝ) + (2/q - 1) by ring, rpow_add hk0, rpow_two]
  have h2 : (3:ℝ) ^ (2/q-1) ≤ k ^ (2/q-1) := rpow_le_rpow (by norm_num) hk he
  have h3 : 0 < (3:ℝ) ^ (2/q-1) := by positivity
  rw [h1, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg k, mul_le_mul_of_nonneg_left h2 (sq_nonneg k)]

lemma sum_bound {q x T : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hT : T = 1 / (3:ℝ) ^ (2/q - 1))
    (hx : (1:ℝ) / (2:ℝ) ^ (1 + 2/q) = x^2/2) :
    ∀ n : ℕ, 2 ≤ n → ∑ k ∈ Icc 2 n, 1 / (k : ℝ) ^ (1 + 2 / q) ≤ x^2/2 + T * (2/5 - 1/((n:ℝ) + 1/2)) := by
  have hT0 : 0 < T := by rw [hT]; positivity
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    push_cast
    rw [hx]; norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm3 : (3:ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 1)
    have hb := term_bound hq1 hq2 hm3
    rw [← hT] at hb
    have hmr : (2:ℝ) ≤ m := by exact_mod_cast hm
    push_cast at hb ⊢
    have ht : T / ((m:ℝ)+1)^2 ≤ T * (1/((m:ℝ)+1/2) - 1/((m:ℝ)+1+1/2)) := by
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ hT0.le
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    nlinarith

theorem solution {p : ℝ} (hp : 2 < p) {n : ℕ} (hn : 2 ≤ n) :
    3 / 32 < (Real.log 2 ^ 2 + 2 * conjExp p ^ 2) / (2 : ℝ) ^ (1 / conjExp p) +
      2 / 3 * (conjExp p / (2 : ℝ) ^ (3 / conjExp p)) - Real.log 2 ^ 2 -
      2 * conjExp p * ∑ k ∈ Icc 2 n, 1 / (k : ℝ) ^ (1 + 2 / conjExp p) -
      (Real.log 2 ^ 2 - conjExp p * Real.log 2 + 3 / 2 * conjExp p ^ 2) /
        (conjExp p * (2 : ℝ) ^ (1 + 2 / conjExp p)) := by
  obtain ⟨hq1, hq2⟩ := conjExp_bounds hp
  set q := conjExp p with hqdef
  have hq0 : 0 < q := by linarith
  set L := Real.log 2 with hL
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  set y := (2:ℝ) ^ (1/q) with hy
  have hy0 : 0 < y := by positivity
  set x := 1 / y with hx
  have hx0 : 0 < x := by positivity
  have e3 : (2:ℝ) ^ (3/q) = y^3 := by
    rw [hy, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num; ring_nf
  have e12 : (2:ℝ) ^ (1 + 2/q) = 2 * y^2 := by
    rw [hy, ← rpow_natCast, ← rpow_mul (by norm_num), rpow_add (by norm_num), rpow_one]
    norm_num; ring_nf
  have hxs : (1:ℝ) / (2:ℝ) ^ (1 + 2/q) = x^2/2 := by rw [e12, hx]; field_simp
  set T := 1 / (3:ℝ) ^ (2/q - 1) with hT
  have hT0 : 0 < T := by positivity
  have hS := sum_bound hq1 hq2 hT hxs n hn
  have hS' : ∑ k ∈ Icc 2 n, 1 / (k : ℝ) ^ (1 + 2 / q) ≤ x^2/2 + T*(2/5) := by
    have : 0 < 1/((n:ℝ) + 1/2) := by positivity
    nlinarith
  -- bound on T
  have hTb : T ≤ (5 - 4/q)/3 := by
    have hqi : 0 < 1/q := by positivity
    have h1 : 0 ≤ 2/q - 1 := by rw [sub_nonneg, le_div_iff₀ hq0]; linarith
    have h2 : 2/q - 1 ≤ 1 := by rw [sub_le_iff_le_add, div_le_iff₀ hq0]; linarith
    have hb : (1 + (-2/3):ℝ)^(2/q-1) ≤ 1 + (2/q-1)*(-2/3) :=
      rpow_one_add_le_one_add_mul_self (by norm_num) h1 h2
    have : (1 + (-2/3):ℝ)^(2/q-1) = T := by
      rw [hT, show (1 + (-2/3):ℝ) = (3:ℝ)⁻¹ by norm_num, inv_rpow (by norm_num), one_div]
    rw [this] at hb
    have e : 1 + (2/q-1)*(-2/3) = (5 - 4/q)/3 := by ring
    linarith
  -- bounds on x
  have hyexp : y = exp (L/q) := by rw [hy, rpow_def_of_pos (by norm_num), hL]; ring_nf
  have h2x : (1+1:ℝ)^(1-1/q) = 2 * x := by
    rw [rpow_def_of_pos (by norm_num), show (1+1:ℝ) = 2 by norm_num, ← hL,
      show L*(1-1/q) = L - L/q by ring, exp_sub, exp_log (by norm_num), hx, hyexp]
    ring
  have hx2 : x ≤ 1 - 1/(2*q) := by
    have hqi : 0 < 1/q := by positivity
    have hqi2 : 1/q ≤ 1 := by rw [div_le_one hq0]; linarith
    have hb : (1+1:ℝ)^(1-1/q) ≤ 1 + (1-1/q)*1 :=
      rpow_one_add_le_one_add_mul_self (by norm_num) (by linarith) (by linarith)
    rw [h2x] at hb
    have : 1/(2*q) = (1/q)/2 := by ring
    rw [this]; linarith
  have hx1 : 1/2 + L*(1-1/q)/2 ≤ x := by
    have h := Real.add_one_le_exp (L*(1-1/q))
    have e : exp (L*(1-1/q)) = 2 * x := by
      rw [← h2x, rpow_def_of_pos (by norm_num), show (1+1:ℝ) = 2 by norm_num, ← hL]
    linarith
  have hP := poly_i1 q x T L hq1 hq2 hx1 hx2 hTb Real.log_two_gt_d9 Real.log_two_lt_d9
  have r1 : (L ^ 2 + 2 * q ^ 2) / y = (L^2 + 2*q^2) * x := by rw [hx]; field_simp
  have r2 : 2 / 3 * (q / y^3) = 2/3*(q*x^3) := by rw [hx]; field_simp
  have r3 : (L ^ 2 - q * L + 3 / 2 * q ^ 2) / (q * (2 * y^2)) = (L^2 - q*L + 3/2*q^2) * x^2 / (2*q) := by
    rw [hx]; field_simp
  rw [e3, e12, r1, r2, r3]
  have := mul_le_mul_of_nonneg_left hS' (by linarith : (0:ℝ) ≤ 2*q)
  linarith
