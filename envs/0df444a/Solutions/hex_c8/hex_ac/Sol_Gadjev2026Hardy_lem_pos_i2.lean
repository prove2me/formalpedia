-- Prove2me | solution 1 for Gadjev2026Hardy.lem_pos_i2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:25:53.354568+00:00
-- url     : https://prove2.me/submissions/c5c3eb4a-9efd-43ef-be84-6f1f4ede7d94

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib

open Finset Real Filter Gadjev2026Hardy

lemma cubic_exp {d : ℝ} (hd : 0 ≤ d) : 1 + d + d^2/2 + d^3/6 ≤ exp d := by
  have := Real.sum_le_exp_of_nonneg hd 4
  simp [Finset.sum_range_succ, Nat.factorial] at this
  linarith

lemma g_anti {u0 u : ℝ} (h0 : 0 ≤ u0) (h : u0 ≤ u) :
    (u^2 - u + 3/2) / exp u ≤ (u0^2 - u0 + 3/2) / exp u0 := by
  rw [div_le_div_iff₀ (exp_pos _) (exp_pos _)]
  have he : exp u = exp u0 * exp (u - u0) := by rw [← exp_add]; ring_nf
  rw [he]
  have hd : 0 ≤ u - u0 := by linarith
  have hc := cubic_exp hd
  have hA : 0 < u0^2 - u0 + 3/2 := by nlinarith
  have : u^2 - u + 3/2 ≤ (u0^2 - u0 + 3/2) * exp (u - u0) := by
    have h2 : u^2 - u + 3/2 ≤ (u0^2 - u0 + 3/2) * (1 + (u-u0) + (u-u0)^2/2 + (u-u0)^3/6) := by
      set d := u - u0 with hdd
      have hu : u = u0 + d := by rw [hdd]; ring
      rw [hu]
      nlinarith [mul_nonneg hd (sq_nonneg (d - 3/4)), mul_nonneg (mul_nonneg hd hd) hd, sq_nonneg (u0 - 3/2), mul_nonneg hd (sq_nonneg (u0-3/2)), mul_nonneg (mul_nonneg hd hd) (sq_nonneg (u0 - 1/2)), mul_nonneg (mul_nonneg hd hd) (mul_nonneg hd (sq_nonneg (u0 - 1/2)))]
    calc _ ≤ _ := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hA.le
  have := mul_le_mul_of_nonneg_right this (exp_pos u0).le
  nlinarith [exp_pos u0]

lemma poly_bound (q w L : ℝ) (hq1 : 1 < q) (hq2 : q < 2) (hw1 : 1/2 ≤ w) (hw2 : w ≤ 1 - 1/(2*q))
   (hL1 : 0.6931471803 < L) (hL2 : L < 0.6931471808) :
   1/20 < 2*q^2 - 3/4 - q*(w*(1+q) - 2/3*w^2) - q/2*((L/q)^2 - L/q + 3/2) * w := by
  have hq0 : 0 < q := by linarith
  have hw2' : 2*q*w ≤ 2*q - 1 := by
    have := mul_le_mul_of_nonneg_left hw2 (by linarith : (0:ℝ) ≤ 2*q)
    rw [mul_sub, mul_one_div_cancel (by positivity)] at this; linarith
  have key : q/2*((L/q)^2 - L/q + 3/2) * w = w*(L^2 - q*L + 3/2*q^2)/(2*q) := by
    field_simp
  rw [key, lt_sub_iff_add_lt, add_div' _ _ _ (by positivity), div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (sub_pos.2 hq1) (sub_pos.2 hq2), mul_nonneg (sub_nonneg.2 hw1) (sub_nonneg.2 hw2'),
    mul_nonneg (sub_nonneg.2 hw1) (sub_pos.2 hq1).le, mul_nonneg (sub_nonneg.2 hw2') (sub_pos.2 hq1).le,
    mul_nonneg (sub_nonneg.2 hw1) (sub_pos.2 hq2).le, mul_nonneg (sub_nonneg.2 hw2') (sub_pos.2 hq2).le]

lemma conjExp_bounds {p : ℝ} (hp : 2 < p) : 1 < conjExp p ∧ conjExp p < 2 := by
  unfold conjExp
  constructor
  · rw [one_lt_div (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem solution {p : ℝ} (hp : 2 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, 2 ≤ i →
      c < 2 * conjExp p ^ 2 - 3 / 4 + 2 * conjExp p / (3 * (i : ℝ) ^ (2 / conjExp p)) -
        2 * conjExp p / (i : ℝ) ^ (1 + 1 / conjExp p) - conjExp p ^ 2 / (i : ℝ) ^ (1 / conjExp p) -
        (Real.log i ^ 2 - conjExp p * Real.log i + 3 / 2 * conjExp p ^ 2) /
          (2 * conjExp p * (i : ℝ) ^ (1 / conjExp p)) := by
  obtain ⟨hq1, hq2⟩ := conjExp_bounds hp
  set q := conjExp p with hqdef
  have hq0 : 0 < q := by linarith
  refine ⟨1/20, by norm_num, ?_⟩
  intro i hi
  have hI : (2:ℝ) ≤ i := by exact_mod_cast hi
  have hI0 : (0:ℝ) < i := by linarith
  set I : ℝ := (i:ℝ) with hIdef
  set L := Real.log 2 with hL
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  set u := Real.log I / q with hu
  set u0 := L / q with hu0
  have hlogI : Real.log I = q * u := by rw [hu]; field_simp
  have hLI : L ≤ Real.log I := Real.log_le_log (by norm_num) hI
  have huu0 : u0 ≤ u := div_le_div_of_nonneg_right hLI hq0.le
  have hu00 : 0 ≤ u0 := by positivity
  have e1 : I ^ (1 / q) = exp u := by rw [rpow_def_of_pos hI0, hu]; ring_nf
  have e2 : I ^ (2 / q) = exp u ^ 2 := by rw [rpow_def_of_pos hI0, hu, ← exp_nat_mul]; ring_nf
  have e3 : I ^ (1 + 1 / q) = I * exp u := by rw [rpow_add hI0, rpow_one, e1]
  rw [e1, e2, e3, hlogI]
  set e := exp u with he
  have hepos : 0 < e := exp_pos u
  set w := 1 / e with hw
  set w0 := 1 / exp u0 with hw0
  have hwle : w ≤ w0 := one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.2 huu0)
  have hw0le : w0 ≤ 1 := by rw [hw0, div_le_one (exp_pos _)]; exact one_le_exp hu00
  have hw0pos : 0 < w := by positivity
  -- bounds on w0
  have hw01 : 1/2 ≤ w0 := by
    rw [hw0, one_div_le_one_div (by norm_num) (exp_pos _)]
    calc exp u0 ≤ exp L := exp_le_exp.2 (div_le_self hL0.le hq1.le)
      _ = 2 := exp_log (by norm_num)
  have hw02 : w0 ≤ 1 - 1/(2*q) := by
    have hqi : 0 < 1/q := by positivity
    have hqi2 : 1/q ≤ 1 := by rw [div_le_one hq0]; linarith
    have hb : (1+1:ℝ)^(1-1/q) ≤ 1 + (1-1/q)*1 :=
      rpow_one_add_le_one_add_mul_self (by norm_num) (by linarith) (by linarith)
    have h2 : (1+1:ℝ)^(1-1/q) = 2 * w0 := by
      rw [rpow_def_of_pos (by norm_num), show (1+1:ℝ) = 2 by norm_num, ← hL,
        show L*(1-1/q) = L - u0 by rw [hu0]; ring, exp_sub, exp_log (by norm_num), hw0]
      ring
    rw [h2] at hb
    have : 1/(2*q) = (1/q)/2 := by ring
    rw [this]; linarith
  have hG := g_anti hu00 huu0
  have hH : w*(1+q) - 2/3*w^2 ≤ w0*(1+q) - 2/3*w0^2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hwle) (by nlinarith : (0:ℝ) ≤ 1 + q - 2/3*(w+w0))]
  have hP := poly_bound q w0 L hq1 hq2 hw01 hw02 Real.log_two_gt_d9 Real.log_two_lt_d9
  have hG' : (u^2 - u + 3/2) * w ≤ ((L/q)^2 - L/q + 3/2) * w0 := by
    rw [hw, hw0, ← hu0, mul_one_div, mul_one_div]; exact hG
  -- main lower bound
  have hmain : 2*q^2 - 3/4 - q*(w*(1+q) - 2/3*w^2) - q/2*(u^2 - u + 3/2) * w ≤
      2 * q ^ 2 - 3 / 4 + 2 * q / (3 * e ^ 2) - 2 * q / (I * e) - q ^ 2 / e -
        ((q * u) ^ 2 - q * (q * u) + 3 / 2 * q ^ 2) / (2 * q * e) := by
    have h1 : 2 * q / (I * e) ≤ q / e := by
      rw [div_le_div_iff₀ (by positivity) hepos]
      nlinarith [mul_le_mul_of_nonneg_right hI (by positivity : (0:ℝ) ≤ q * e)]
    have h2 : 2 * q / (3 * e ^ 2) = 2/3*q*w^2 := by rw [hw]; field_simp
    have h3 : q ^ 2 / e = q^2 * w := by rw [hw]; field_simp
    have h4 : ((q * u) ^ 2 - q * (q * u) + 3 / 2 * q ^ 2) / (2 * q * e) = q/2*(u^2-u+3/2)*w := by
      rw [hw]; field_simp
    have h5 : q / e = q * w := by rw [hw]; field_simp
    rw [h2, h3, h4]; rw [h5] at h1; linarith
  have : q/2*(u^2 - u + 3/2) * w ≤ q/2*((L/q)^2 - L/q + 3/2) * w0 := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hG' (by positivity)
  have hqH := mul_le_mul_of_nonneg_left hH hq0.le
  linarith
