-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_entropy_inverse_bound_corrected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:33.513318+00:00
-- url     : https://prove2.me/submissions/f36f182f-ae71-4e1f-bd1c-b4e05da4788b

import Mathlib

theorem solution (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    (-x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)) /
      (2 * Real.logb 2 (4 / (-x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)))) ≤ x := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : (1:ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  set L := Real.log 2 with hLdef
  set Hn : ℝ := -x * Real.log x - (1 - x) * Real.log (1 - x) with hHn
  have h1x : 0 < 1 - x := by linarith
  have hlogx : Real.log x < 0 := Real.log_neg hx0 (by linarith)
  have hlog1x : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1x.le (by linarith)
  have hHpos : 0 < Hn := by
    rw [hHn]
    have : 0 < -x * Real.log x := by nlinarith
    have : 0 ≤ -(1 - x) * Real.log (1 - x) := by nlinarith
    linarith
  -- rewrite the base-2 expression
  have hH2 : -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) = Hn / L := by
    simp only [Real.logb, hHn]; field_simp; rw [hLdef]; ring
  rw [hH2]
  set t : ℝ := 1 - Real.log x with ht
  -- Fact A: Hn ≤ x t
  have hA : Hn ≤ x * t := by
    have h := Real.one_sub_inv_le_log_of_pos h1x
    have : -(1 - x) * Real.log (1 - x) ≤ x := by
      have e : (1 - x) * (1 - (1 - x)⁻¹) = -x := by field_simp; ring
      have := mul_le_mul_of_nonneg_left h h1x.le
      linarith
    rw [hHn, ht]; nlinarith
  -- Fact B: x t ≤ 2x log(4L/(x t))
  have hxt : 0 < x * t := lt_of_lt_of_le hHpos hA
  have ht1 : 1 < t := by rw [ht]; linarith
  have hxe : x = Real.exp (1 - t) := by
    rw [ht]; simp [Real.exp_log hx0]
  have hB : t ≤ 2 * Real.log (4 * L / (x * t)) := by
    -- equivalent: x t e^{t/2} ≤ 4L
    have key : x * t * Real.exp (t / 2) ≤ 4 * L := by
      rw [hxe]
      have hs := Real.add_one_le_exp (t / 2 - 1)
      -- t e^{1 - t/2} ≤ 2
      have h2 : t * Real.exp (1 - t / 2) ≤ 2 := by
        have hpos : 0 < Real.exp (1 - t / 2) := Real.exp_pos _
        have e : Real.exp (t / 2 - 1) * Real.exp (1 - t / 2) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith
      have e2 : Real.exp (1 - t) * t * Real.exp (t / 2) = t * Real.exp (1 - t / 2) := by
        rw [mul_comm (Real.exp (1 - t)) t, mul_assoc, ← Real.exp_add]; ring_nf
      rw [e2]; linarith
    have hpos : 0 < 4 * L / (x * t) := by positivity
    have : Real.exp (t / 2) ≤ 4 * L / (x * t) := by
      rw [le_div_iff₀ hxt]; linarith
    have := Real.log_le_log (Real.exp_pos _) this
    rw [Real.log_exp] at this; linarith
  -- Fact C: log(4L/(x t)) ≤ log(4L/Hn)
  have hC : Real.log (4 * L / (x * t)) ≤ Real.log (4 * L / Hn) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hHpos hA
  have hmain : Hn ≤ 2 * x * Real.log (4 * L / Hn) := by
    have : x * t ≤ 2 * x * Real.log (4 * L / (x * t)) := by nlinarith
    nlinarith
  -- convert to the base-2 statement
  have hlogb : Real.logb 2 (4 / (Hn / L)) = Real.log (4 * L / Hn) / L := by
    rw [Real.logb]; congr 1; field_simp
  rw [hlogb]
  have hlogpos : 0 < Real.log (4 * L / Hn) := by
    -- Hn ≤ x t ≤ 1 < 4L
    have hxt1 : x * t ≤ 1 := by
      rw [ht]
      have := Real.one_sub_inv_le_log_of_pos hx0
      have e : x * (1 - x⁻¹) = x - 1 := by field_simp
      have := mul_le_mul_of_nonneg_left this hx0.le
      nlinarith
    apply Real.log_pos
    rw [lt_div_iff₀ hHpos]; linarith
  rw [div_le_iff₀ (by positivity)]
  have e : Hn / L = Hn * (1 / L) := by ring
  have e2 : x * (2 * (Real.log (4 * L / Hn) / L)) = (2 * x * Real.log (4 * L / Hn)) * (1 / L) := by
    ring
  rw [e, e2]
  exact mul_le_mul_of_nonneg_right hmain (by positivity)
