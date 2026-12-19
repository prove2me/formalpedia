-- Prove2me | solution 1 for ChoresWMMS.alpha_lower_piece_2_0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:55:26.6242+00:00
-- url     : https://prove2.me/submissions/6d843056-f2d0-40d2-9fb0-f3328f650df9

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

open Real

namespace L41

/-- The analysis parameter `α(ρ,r)` of Nguyen–Elbassioni–Rothe, eq. (3). -/
noncomputable def α (ρ r : ℝ) : ℝ := ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)

theorem den_pos {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) : 0 < (1 + Real.log ρ) / ρ - 1 / r := by
  have hρ0 : 0 < ρ := by linarith
  have hl : 0 < Real.log ρ := Real.log_pos hρ
  have h1 : 1 / r < 1 / ρ := one_div_lt_one_div_of_lt hρ0 hρr
  have h2 : 1 / ρ < (1 + Real.log ρ) / ρ := div_lt_div_of_pos_right (by linarith) hρ0
  linarith

theorem core {ρ r m : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (hm : 0 < m)
    (h : m * ((1 + Real.log ρ) / ρ) ≤ 2 + Real.log m - Real.log ρ) : ρ + m ≤ α ρ r := by
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by linarith
  have hA := den_pos hρ hρr
  unfold α
  have hlog : Real.log (r / ρ) = (Real.log m - Real.log ρ) + Real.log (r / m) := by
    rw [Real.log_div (ne_of_gt hr0) (ne_of_gt hρ0), Real.log_div (ne_of_gt hr0) (ne_of_gt hm)]; ring
  have hrm : 1 - m / r ≤ Real.log (r / m) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hr0 hm)
    rwa [inv_div] at this
  have key : m * ((1 + Real.log ρ) / ρ - 1 / r) ≤ 1 + Real.log (r / ρ) := by
    rw [hlog]
    have : m * (1 / r) = m / r := by ring
    nlinarith
  have : m ≤ (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := by
    rw [le_div_iff₀ hA]; linarith
  linarith

theorem ival {ρ r : ℝ} (a b m gb gm Ugb Lgm : ℝ) (hρ : 1 < ρ) (hρr : ρ < r) (ha : 1 ≤ a)
    (hρa : a ≤ ρ) (hρb : ρ ≤ b) (hm : 0 < m) (hgb : 0 < gb) (hgm : 0 < gm)
    (hma : (20621/5000 : ℝ) - a ≤ m) (hUgb : Real.log gb ≤ Ugb) (hLgm : Lgm ≤ Real.log gm)
    (hU0 : 0 ≤ Ugb + b / gb - 1)
    (hchk : m * (1 + (Ugb + b / gb - 1)) / a ≤ 2 + (Lgm + 1 - gm / m) - (Ugb + b / gb - 1)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  have hρ0 : 0 < ρ := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlogρ : Real.log ρ ≤ Ugb + b / gb - 1 := by
    have h1 : Real.log ρ ≤ Real.log b := Real.log_le_log hρ0 hρb
    have h2 : Real.log (b / gb) ≤ b / gb - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 hgb)
    rw [Real.log_div (ne_of_gt hb0) (ne_of_gt hgb)] at h2
    linarith
  have hlogm : Lgm + 1 - gm / m ≤ Real.log m := by
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hm hgm)
    rw [inv_div, Real.log_div (ne_of_gt hm) (ne_of_gt hgm)] at h2
    linarith
  have hl0 : 0 ≤ Real.log ρ := Real.log_nonneg (le_of_lt hρ)
  have hfrac : (1 + Real.log ρ) / ρ ≤ (1 + (Ugb + b / gb - 1)) / a := by
    apply div_le_div₀ (by linarith) (by linarith) ha0 hρa
  have h : m * ((1 + Real.log ρ) / ρ) ≤ 2 + Real.log m - Real.log ρ := by
    have := mul_le_mul_of_nonneg_left hfrac (le_of_lt hm)
    have e : m * ((1 + (Ugb + b / gb - 1)) / a) = m * (1 + (Ugb + b / gb - 1)) / a := by ring
    linarith
  have := core hρ hρr hm h
  linarith


theorem lg0 : (1002694529/10000000000 : ℝ) ≤ Real.log (283/256 : ℝ) ∧ Real.log (283/256 : ℝ) ≤ (1002694533/10000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (27/283 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (27/283 : ℝ)) = - Real.log (283/256 : ℝ) := by
    rw [show (1 : ℝ) - (27/283 : ℝ) = ((283/256 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg1 : (126440569/1250000000 : ℝ) ≤ Real.log (1133/1024 : ℝ) ∧ Real.log (1133/1024 : ℝ) ≤ (202304911/2000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (109/1133 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (109/1133 : ℝ)) = - Real.log (1133/1024 : ℝ) := by
    rw [show (1 : ℝ) - (109/1133 : ℝ) = ((1133/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg2 : (31885837/312500000 : ℝ) ≤ Real.log (567/512 : ℝ) ∧ Real.log (567/512 : ℝ) ≤ (255086697/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (55/567 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (55/567 : ℝ)) = - Real.log (567/512 : ℝ) := by
    rw [show (1 : ℝ) - (55/567 : ℝ) = ((567/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg3 : (1029161241/10000000000 : ℝ) ≤ Real.log (1135/1024 : ℝ) ∧ Real.log (1135/1024 : ℝ) ≤ (257290311/2500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (111/1135 : ℝ)) (by norm_num [abs_of_pos]) 9
  have h1 : Real.log (1 - (111/1135 : ℝ)) = - Real.log (1135/1024 : ℝ) := by
    rw [show (1 : ℝ) - (111/1135 : ℝ) = ((1135/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  constructor <;> linarith [h2.1, h2.2]

theorem lg4 : (11038071049/10000000000 : ℝ) ≤ Real.log (193/64 : ℝ) ∧ Real.log (193/64 : ℝ) ≤ (551903553/500000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (65/193 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (65/193 : ℝ)) = - Real.log (193/128 : ℝ) := by
    rw [show (1 : ℝ) - (65/193 : ℝ) = ((193/128 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (193/64 : ℝ) = 1 * Real.log 2 + Real.log (193/128 : ℝ) := by
    rw [show (193/64 : ℝ) = (2:ℝ) ^ 1 * (193/128 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg5 : (11044545637/10000000000 : ℝ) ≤ Real.log (1545/512 : ℝ) ∧ Real.log (1545/512 : ℝ) ≤ (690284103/625000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (521/1545 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (521/1545 : ℝ)) = - Real.log (1545/1024 : ℝ) := by
    rw [show (1 : ℝ) - (521/1545 : ℝ) = ((1545/1024 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (1545/512 : ℝ) = 1 * Real.log 2 + Real.log (1545/1024 : ℝ) := by
    rw [show (1545/512 : ℝ) = (2:ℝ) ^ 1 * (1545/1024 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem lg6 : (2210203207/2000000000 : ℝ) ≤ Real.log (773/256 : ℝ) ∧ Real.log (773/256 : ℝ) ≤ (5525508023/5000000000 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (261/773 : ℝ)) (by norm_num [abs_of_pos]) 20
  have h1 : Real.log (1 - (261/773 : ℝ)) = - Real.log (773/512 : ℝ) := by
    rw [show (1 : ℝ) - (261/773 : ℝ) = ((773/512 : ℝ))⁻¹ by norm_num, Real.log_inv]
  rw [h1] at h
  have h2 := abs_le.mp h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  norm_num [abs_of_pos] at h2
  have l2 := Real.log_two_gt_d9
  have u2 := Real.log_two_lt_d9
  have e : Real.log (773/256 : ℝ) = 1 * Real.log 2 + Real.log (773/512 : ℝ) := by
    rw [show (773/256 : ℝ) = (2:ℝ) ^ 1 * (773/512 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  rw [e]; constructor <;> linarith [h2.1, h2.2]

theorem cov312 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452543059/1310720000 : ℝ) ≤ ρ) (hb : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r :=
  ival (1452543059/1310720000 : ℝ) (36313967/32768000 : ℝ) (790625673/262144000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)

theorem cov311 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726263719/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452543059/1310720000 : ℝ) with hb | hb
  · exact ival (726263719/655360000 : ℝ) (1452543059/1310720000 : ℝ) (1976571993/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov312 hρ hρr (by linarith) hc

theorem cov310 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452511817/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726263719/655360000 : ℝ) with hb | hb
  · exact ival (1452511817/1310720000 : ℝ) (726263719/655360000 : ℝ) (3953159607/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov311 hρ hρr (by linarith) hc

theorem cov309 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363124049/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452511817/1310720000 : ℝ) with hb | hb
  · exact ival (363124049/327680000 : ℝ) (1452511817/1310720000 : ℝ) (988293807/327680000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov310 hρ hρr (by linarith) hc

theorem cov308 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (58099223/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363124049/327680000 : ℝ) with hb | hb
  · exact ival (58099223/52428800 : ℝ) (363124049/327680000 : ℝ) (3953190849/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov309 hρ hρr (by linarith) hc

theorem cov307 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726232477/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (58099223/52428800 : ℝ) with hb | hb
  · exact ival (726232477/655360000 : ℝ) (58099223/52428800 : ℝ) (395320647/131072000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov308 hρ hρr (by linarith) hc

theorem cov306 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452449333/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726232477/655360000 : ℝ) with hb | hb
  · exact ival (1452449333/1310720000 : ℝ) (726232477/655360000 : ℝ) (3953222091/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov307 hρ hρr (by linarith) hc

theorem cov305 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90777107/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452449333/1310720000 : ℝ) with hb | hb
  · exact ival (90777107/81920000 : ℝ) (1452449333/1310720000 : ℝ) (247077357/81920000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov306 hρ hρr (by linarith) hc

theorem cov304 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452418091/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90777107/81920000 : ℝ) with hb | hb
  · exact ival (1452418091/1310720000 : ℝ) (90777107/81920000 : ℝ) (3953253333/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov305 hρ hρr (by linarith) hc

theorem cov303 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145240247/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452418091/1310720000 : ℝ) with hb | hb
  · exact ival (145240247/131072000 : ℝ) (1452418091/1310720000 : ℝ) (1976634477/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov304 hρ hρr (by linarith) hc

theorem cov302 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452386849/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145240247/131072000 : ℝ) with hb | hb
  · exact ival (1452386849/1310720000 : ℝ) (145240247/131072000 : ℝ) (158131383/52428800 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov303 hρ hρr (by linarith) hc

theorem cov301 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363092807/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452386849/1310720000 : ℝ) with hb | hb
  · exact ival (363092807/327680000 : ℝ) (1452386849/1310720000 : ℝ) (988325049/327680000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov302 hρ hρr (by linarith) hc

theorem cov300 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452355607/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363092807/327680000 : ℝ) with hb | hb
  · exact ival (1452355607/1310720000 : ℝ) (363092807/327680000 : ℝ) (3953315817/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov301 hρ hρr (by linarith) hc

theorem cov299 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726169993/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452355607/1310720000 : ℝ) with hb | hb
  · exact ival (726169993/655360000 : ℝ) (1452355607/1310720000 : ℝ) (1976665719/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov300 hρ hρr (by linarith) hc

theorem cov298 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290464873/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726169993/655360000 : ℝ) with hb | hb
  · exact ival (290464873/262144000 : ℝ) (726169993/655360000 : ℝ) (3953347059/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov299 hρ hρr (by linarith) hc

theorem cov297 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181538593/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290464873/262144000 : ℝ) with hb | hb
  · exact ival (181538593/163840000 : ℝ) (290464873/262144000 : ℝ) (98834067/32768000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov298 hρ hρr (by linarith) hc

theorem cov296 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452293123/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181538593/163840000 : ℝ) with hb | hb
  · exact ival (1452293123/1310720000 : ℝ) (181538593/163840000 : ℝ) (3953378301/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov297 hρ hρr (by linarith) hc

theorem cov295 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726138751/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452293123/1310720000 : ℝ) with hb | hb
  · exact ival (726138751/655360000 : ℝ) (1452293123/1310720000 : ℝ) (1976696961/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov296 hρ hρr (by linarith) hc

theorem cov294 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452261881/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726138751/655360000 : ℝ) with hb | hb
  · exact ival (1452261881/1310720000 : ℝ) (726138751/655360000 : ℝ) (3953409543/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov295 hρ hρr (by linarith) hc

theorem cov293 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72612313/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452261881/1310720000 : ℝ) with hb | hb
  · exact ival (72612313/65536000 : ℝ) (1452261881/1310720000 : ℝ) (988356291/327680000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov294 hρ hρr (by linarith) hc

theorem cov292 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452230639/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72612313/65536000 : ℝ) with hb | hb
  · exact ival (1452230639/1310720000 : ℝ) (72612313/65536000 : ℝ) (790688157/262144000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov293 hρ hρr (by linarith) hc

theorem cov291 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726107509/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452230639/1310720000 : ℝ) with hb | hb
  · exact ival (726107509/655360000 : ℝ) (1452230639/1310720000 : ℝ) (1976728203/655360000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov292 hρ hρr (by linarith) hc

theorem cov290 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452199397/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726107509/655360000 : ℝ) with hb | hb
  · exact ival (1452199397/1310720000 : ℝ) (726107509/655360000 : ℝ) (3953472027/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov291 hρ hρr (by linarith) hc

theorem cov289 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45380743/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452199397/1310720000 : ℝ) with hb | hb
  · exact ival (45380743/40960000 : ℝ) (1452199397/1310720000 : ℝ) (123546489/40960000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov290 hρ hρr (by linarith) hc

theorem cov288 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290433631/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45380743/40960000 : ℝ) with hb | hb
  · exact ival (290433631/262144000 : ℝ) (45380743/40960000 : ℝ) (3953503269/1310720000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov289 hρ hρr (by linarith) hc

theorem cov287 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726076267/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290433631/262144000 : ℝ) with hb | hb
  · exact ival (726076267/655360000 : ℝ) (290433631/262144000 : ℝ) (395351889/131072000 : ℝ) (1135/1024 : ℝ) (193/64 : ℝ) (257290311/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg3.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov288 hρ hρr (by linarith) hc

theorem cov286 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452136913/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726076267/655360000 : ℝ) with hb | hb
  · exact ival (1452136913/1310720000 : ℝ) (726076267/655360000 : ℝ) (3953534511/1310720000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov287 hρ hρr (by linarith) hc

theorem cov285 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (363030323/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452136913/1310720000 : ℝ) with hb | hb
  · exact ival (363030323/327680000 : ℝ) (1452136913/1310720000 : ℝ) (988387533/327680000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov286 hρ hρr (by linarith) hc

theorem cov284 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452105671/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (363030323/327680000 : ℝ) with hb | hb
  · exact ival (1452105671/1310720000 : ℝ) (363030323/327680000 : ℝ) (3953565753/1310720000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov285 hρ hρr (by linarith) hc

theorem cov283 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29041801/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452105671/1310720000 : ℝ) with hb | hb
  · exact ival (29041801/26214400 : ℝ) (1452105671/1310720000 : ℝ) (1976790687/655360000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov284 hρ hρr (by linarith) hc

theorem cov282 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452074429/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29041801/26214400 : ℝ) with hb | hb
  · exact ival (1452074429/1310720000 : ℝ) (29041801/26214400 : ℝ) (790719399/262144000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov283 hρ hρr (by linarith) hc

theorem cov281 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181507351/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452074429/1310720000 : ℝ) with hb | hb
  · exact ival (181507351/163840000 : ℝ) (1452074429/1310720000 : ℝ) (494201577/163840000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov282 hρ hρr (by linarith) hc

theorem cov280 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1452043187/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181507351/163840000 : ℝ) with hb | hb
  · exact ival (1452043187/1310720000 : ℝ) (181507351/163840000 : ℝ) (3953628237/1310720000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov281 hρ hρr (by linarith) hc

theorem cov279 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (726013783/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1452043187/1310720000 : ℝ) with hb | hb
  · exact ival (726013783/655360000 : ℝ) (1452043187/1310720000 : ℝ) (1976821929/655360000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov280 hρ hρr (by linarith) hc

theorem cov278 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290402389/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (726013783/655360000 : ℝ) with hb | hb
  · exact ival (290402389/262144000 : ℝ) (726013783/655360000 : ℝ) (3953659479/1310720000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov279 hρ hρr (by linarith) hc

theorem cov277 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362999081/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290402389/262144000 : ℝ) with hb | hb
  · exact ival (362999081/327680000 : ℝ) (290402389/262144000 : ℝ) (39536751/13107200 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov278 hρ hρr (by linarith) hc

theorem cov276 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451980703/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362999081/327680000 : ℝ) with hb | hb
  · exact ival (1451980703/1310720000 : ℝ) (362999081/327680000 : ℝ) (3953690721/1310720000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov277 hρ hρr (by linarith) hc

theorem cov275 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725982541/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451980703/1310720000 : ℝ) with hb | hb
  · exact ival (725982541/655360000 : ℝ) (1451980703/1310720000 : ℝ) (1976853171/655360000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov276 hρ hρr (by linarith) hc

theorem cov274 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451949461/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725982541/655360000 : ℝ) with hb | hb
  · exact ival (1451949461/1310720000 : ℝ) (725982541/655360000 : ℝ) (3953721963/1310720000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov275 hρ hρr (by linarith) hc

theorem cov273 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (18149173/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451949461/1310720000 : ℝ) with hb | hb
  · exact ival (18149173/16384000 : ℝ) (1451949461/1310720000 : ℝ) (247108599/81920000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov274 hρ hρr (by linarith) hc

theorem cov272 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451918219/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (18149173/16384000 : ℝ) with hb | hb
  · exact ival (1451918219/1310720000 : ℝ) (18149173/16384000 : ℝ) (790750641/262144000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov273 hρ hρr (by linarith) hc

theorem cov271 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725951299/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451918219/1310720000 : ℝ) with hb | hb
  · exact ival (725951299/655360000 : ℝ) (1451918219/1310720000 : ℝ) (1976884413/655360000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov272 hρ hρr (by linarith) hc

theorem cov270 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451886977/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725951299/655360000 : ℝ) with hb | hb
  · exact ival (1451886977/1310720000 : ℝ) (725951299/655360000 : ℝ) (3953784447/1310720000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov271 hρ hρr (by linarith) hc

theorem cov269 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362967839/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451886977/1310720000 : ℝ) with hb | hb
  · exact ival (362967839/327680000 : ℝ) (1451886977/1310720000 : ℝ) (988450017/327680000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov270 hρ hρr (by linarith) hc

theorem cov268 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290371147/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362967839/327680000 : ℝ) with hb | hb
  · exact ival (290371147/262144000 : ℝ) (362967839/327680000 : ℝ) (3953815689/1310720000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov269 hρ hρr (by linarith) hc

theorem cov267 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725920057/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290371147/262144000 : ℝ) with hb | hb
  · exact ival (725920057/655360000 : ℝ) (290371147/262144000 : ℝ) (395383131/131072000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov268 hρ hρr (by linarith) hc

theorem cov266 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451824493/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725920057/655360000 : ℝ) with hb | hb
  · exact ival (1451824493/1310720000 : ℝ) (725920057/655360000 : ℝ) (3953846931/1310720000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov267 hρ hρr (by linarith) hc

theorem cov265 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181476109/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451824493/1310720000 : ℝ) with hb | hb
  · exact ival (181476109/163840000 : ℝ) (1451824493/1310720000 : ℝ) (494232819/163840000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov266 hρ hρr (by linarith) hc

theorem cov264 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451793251/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181476109/163840000 : ℝ) with hb | hb
  · exact ival (1451793251/1310720000 : ℝ) (181476109/163840000 : ℝ) (3953878173/1310720000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov265 hρ hρr (by linarith) hc

theorem cov263 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145177763/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451793251/1310720000 : ℝ) with hb | hb
  · exact ival (145177763/131072000 : ℝ) (1451793251/1310720000 : ℝ) (1976946897/655360000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov264 hρ hρr (by linarith) hc

theorem cov262 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451762009/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145177763/131072000 : ℝ) with hb | hb
  · exact ival (1451762009/1310720000 : ℝ) (145177763/131072000 : ℝ) (790781883/262144000 : ℝ) (567/512 : ℝ) (193/64 : ℝ) (255086697/2500000000 : ℝ) (11038071049/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg4.1 (by norm_num) (by norm_num)
  · exact cov263 hρ hρr (by linarith) hc

theorem cov261 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362936597/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451762009/1310720000 : ℝ) with hb | hb
  · exact ival (362936597/327680000 : ℝ) (1451762009/1310720000 : ℝ) (988481259/327680000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov262 hρ hρr (by linarith) hc

theorem cov260 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451730767/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362936597/327680000 : ℝ) with hb | hb
  · exact ival (1451730767/1310720000 : ℝ) (362936597/327680000 : ℝ) (3953940657/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov261 hρ hρr (by linarith) hc

theorem cov259 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725857573/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451730767/1310720000 : ℝ) with hb | hb
  · exact ival (725857573/655360000 : ℝ) (1451730767/1310720000 : ℝ) (1976978139/655360000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov260 hρ hρr (by linarith) hc

theorem cov258 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (58067981/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725857573/655360000 : ℝ) with hb | hb
  · exact ival (58067981/52428800 : ℝ) (725857573/655360000 : ℝ) (3953971899/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov259 hρ hρr (by linarith) hc

theorem cov257 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22682561/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (58067981/52428800 : ℝ) with hb | hb
  · exact ival (22682561/20480000 : ℝ) (58067981/52428800 : ℝ) (12356211/4096000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov258 hρ hρr (by linarith) hc

theorem cov256 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451668283/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22682561/20480000 : ℝ) with hb | hb
  · exact ival (1451668283/1310720000 : ℝ) (22682561/20480000 : ℝ) (3954003141/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov257 hρ hρr (by linarith) hc

theorem cov255 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725826331/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451668283/1310720000 : ℝ) with hb | hb
  · exact ival (725826331/655360000 : ℝ) (1451668283/1310720000 : ℝ) (1977009381/655360000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov256 hρ hρr (by linarith) hc

theorem cov254 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451637041/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725826331/655360000 : ℝ) with hb | hb
  · exact ival (1451637041/1310720000 : ℝ) (725826331/655360000 : ℝ) (3954034383/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov255 hρ hρr (by linarith) hc

theorem cov253 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72581071/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451637041/1310720000 : ℝ) with hb | hb
  · exact ival (72581071/65536000 : ℝ) (1451637041/1310720000 : ℝ) (988512501/327680000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov254 hρ hρr (by linarith) hc

theorem cov252 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451605799/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72581071/65536000 : ℝ) with hb | hb
  · exact ival (1451605799/1310720000 : ℝ) (72581071/65536000 : ℝ) (6326505/2097152 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov253 hρ hρr (by linarith) hc

theorem cov251 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725795089/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451605799/1310720000 : ℝ) with hb | hb
  · exact ival (725795089/655360000 : ℝ) (1451605799/1310720000 : ℝ) (1977040623/655360000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov252 hρ hρr (by linarith) hc

theorem cov250 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451574557/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725795089/655360000 : ℝ) with hb | hb
  · exact ival (1451574557/1310720000 : ℝ) (725795089/655360000 : ℝ) (3954096867/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov251 hρ hρr (by linarith) hc

theorem cov249 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181444867/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451574557/1310720000 : ℝ) with hb | hb
  · exact ival (181444867/163840000 : ℝ) (1451574557/1310720000 : ℝ) (494264061/163840000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov250 hρ hρr (by linarith) hc

theorem cov248 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290308663/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181444867/163840000 : ℝ) with hb | hb
  · exact ival (290308663/262144000 : ℝ) (181444867/163840000 : ℝ) (3954128109/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov249 hρ hρr (by linarith) hc

theorem cov247 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725763847/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290308663/262144000 : ℝ) with hb | hb
  · exact ival (725763847/655360000 : ℝ) (290308663/262144000 : ℝ) (395414373/131072000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov248 hρ hρr (by linarith) hc

theorem cov246 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451512073/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725763847/655360000 : ℝ) with hb | hb
  · exact ival (1451512073/1310720000 : ℝ) (725763847/655360000 : ℝ) (3954159351/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov247 hρ hρr (by linarith) hc

theorem cov245 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362874113/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451512073/1310720000 : ℝ) with hb | hb
  · exact ival (362874113/327680000 : ℝ) (1451512073/1310720000 : ℝ) (988543743/327680000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov246 hρ hρr (by linarith) hc

theorem cov244 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451480831/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362874113/327680000 : ℝ) with hb | hb
  · exact ival (1451480831/1310720000 : ℝ) (362874113/327680000 : ℝ) (3954190593/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov245 hρ hρr (by linarith) hc

theorem cov243 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145146521/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451480831/1310720000 : ℝ) with hb | hb
  · exact ival (145146521/131072000 : ℝ) (1451480831/1310720000 : ℝ) (1977103107/655360000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov244 hρ hρr (by linarith) hc

theorem cov242 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451449589/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145146521/131072000 : ℝ) with hb | hb
  · exact ival (1451449589/1310720000 : ℝ) (145146521/131072000 : ℝ) (790844367/262144000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov243 hρ hρr (by linarith) hc

theorem cov241 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90714623/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451449589/1310720000 : ℝ) with hb | hb
  · exact ival (90714623/81920000 : ℝ) (1451449589/1310720000 : ℝ) (247139841/81920000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov242 hρ hρr (by linarith) hc

theorem cov240 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451418347/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90714623/81920000 : ℝ) with hb | hb
  · exact ival (1451418347/1310720000 : ℝ) (90714623/81920000 : ℝ) (3954253077/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov241 hρ hρr (by linarith) hc

theorem cov239 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725701363/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451418347/1310720000 : ℝ) with hb | hb
  · exact ival (725701363/655360000 : ℝ) (1451418347/1310720000 : ℝ) (1977134349/655360000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov240 hρ hρr (by linarith) hc

theorem cov238 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290277421/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725701363/655360000 : ℝ) with hb | hb
  · exact ival (290277421/262144000 : ℝ) (725701363/655360000 : ℝ) (3954284319/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov239 hρ hρr (by linarith) hc

theorem cov237 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362842871/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290277421/262144000 : ℝ) with hb | hb
  · exact ival (362842871/327680000 : ℝ) (290277421/262144000 : ℝ) (197714997/65536000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov238 hρ hρr (by linarith) hc

theorem cov236 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451355863/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362842871/327680000 : ℝ) with hb | hb
  · exact ival (1451355863/1310720000 : ℝ) (362842871/327680000 : ℝ) (3954315561/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov237 hρ hρr (by linarith) hc

theorem cov235 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725670121/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451355863/1310720000 : ℝ) with hb | hb
  · exact ival (725670121/655360000 : ℝ) (1451355863/1310720000 : ℝ) (1977165591/655360000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov236 hρ hρr (by linarith) hc

theorem cov234 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451324621/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725670121/655360000 : ℝ) with hb | hb
  · exact ival (1451324621/1310720000 : ℝ) (725670121/655360000 : ℝ) (3954346803/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov235 hρ hρr (by linarith) hc

theorem cov233 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451309/1310720 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451324621/1310720000 : ℝ) with hb | hb
  · exact ival (1451309/1310720 : ℝ) (1451324621/1310720000 : ℝ) (494295303/163840000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov234 hρ hρr (by linarith) hc

theorem cov232 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451293379/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451309/1310720 : ℝ) with hb | hb
  · exact ival (1451293379/1310720000 : ℝ) (1451309/1310720 : ℝ) (790875609/262144000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov233 hρ hρr (by linarith) hc

theorem cov231 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725638879/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451293379/1310720000 : ℝ) with hb | hb
  · exact ival (725638879/655360000 : ℝ) (1451293379/1310720000 : ℝ) (1977196833/655360000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov232 hρ hρr (by linarith) hc

theorem cov230 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451262137/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725638879/655360000 : ℝ) with hb | hb
  · exact ival (1451262137/1310720000 : ℝ) (725638879/655360000 : ℝ) (3954409287/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov231 hρ hρr (by linarith) hc

theorem cov229 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362811629/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451262137/1310720000 : ℝ) with hb | hb
  · exact ival (362811629/327680000 : ℝ) (1451262137/1310720000 : ℝ) (988606227/327680000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov230 hρ hρr (by linarith) hc

theorem cov228 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290246179/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362811629/327680000 : ℝ) with hb | hb
  · exact ival (290246179/262144000 : ℝ) (362811629/327680000 : ℝ) (3954440529/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov229 hρ hρr (by linarith) hc

theorem cov227 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725607637/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290246179/262144000 : ℝ) with hb | hb
  · exact ival (725607637/655360000 : ℝ) (290246179/262144000 : ℝ) (79089123/26214400 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov228 hρ hρr (by linarith) hc

theorem cov226 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451199653/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725607637/655360000 : ℝ) with hb | hb
  · exact ival (1451199653/1310720000 : ℝ) (725607637/655360000 : ℝ) (3954471771/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov227 hρ hρr (by linarith) hc

theorem cov225 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45349501/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451199653/1310720000 : ℝ) with hb | hb
  · exact ival (45349501/40960000 : ℝ) (1451199653/1310720000 : ℝ) (123577731/40960000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov226 hρ hρr (by linarith) hc

theorem cov224 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451168411/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45349501/40960000 : ℝ) with hb | hb
  · exact ival (1451168411/1310720000 : ℝ) (45349501/40960000 : ℝ) (3954503013/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov225 hρ hρr (by linarith) hc

theorem cov223 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145115279/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451168411/1310720000 : ℝ) with hb | hb
  · exact ival (145115279/131072000 : ℝ) (1451168411/1310720000 : ℝ) (1977259317/655360000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov224 hρ hρr (by linarith) hc

theorem cov222 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451137169/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145115279/131072000 : ℝ) with hb | hb
  · exact ival (1451137169/1310720000 : ℝ) (145115279/131072000 : ℝ) (790906851/262144000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov223 hρ hρr (by linarith) hc

theorem cov221 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362780387/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451137169/1310720000 : ℝ) with hb | hb
  · exact ival (362780387/327680000 : ℝ) (1451137169/1310720000 : ℝ) (988637469/327680000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov222 hρ hρr (by linarith) hc

theorem cov220 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451105927/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362780387/327680000 : ℝ) with hb | hb
  · exact ival (1451105927/1310720000 : ℝ) (362780387/327680000 : ℝ) (3954565497/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov221 hρ hρr (by linarith) hc

theorem cov219 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725545153/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451105927/1310720000 : ℝ) with hb | hb
  · exact ival (725545153/655360000 : ℝ) (1451105927/1310720000 : ℝ) (1977290559/655360000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov220 hρ hρr (by linarith) hc

theorem cov218 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290214937/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725545153/655360000 : ℝ) with hb | hb
  · exact ival (290214937/262144000 : ℝ) (725545153/655360000 : ℝ) (3954596739/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov219 hρ hρr (by linarith) hc

theorem cov217 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181382383/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290214937/262144000 : ℝ) with hb | hb
  · exact ival (181382383/163840000 : ℝ) (290214937/262144000 : ℝ) (98865309/32768000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov218 hρ hρr (by linarith) hc

theorem cov216 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451043443/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181382383/163840000 : ℝ) with hb | hb
  · exact ival (1451043443/1310720000 : ℝ) (181382383/163840000 : ℝ) (3954627981/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov217 hρ hρr (by linarith) hc

theorem cov215 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725513911/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451043443/1310720000 : ℝ) with hb | hb
  · exact ival (725513911/655360000 : ℝ) (1451043443/1310720000 : ℝ) (1977321801/655360000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov216 hρ hρr (by linarith) hc

theorem cov214 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1451012201/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725513911/655360000 : ℝ) with hb | hb
  · exact ival (1451012201/1310720000 : ℝ) (725513911/655360000 : ℝ) (3954659223/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov215 hρ hρr (by linarith) hc

theorem cov213 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72549829/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1451012201/1310720000 : ℝ) with hb | hb
  · exact ival (72549829/65536000 : ℝ) (1451012201/1310720000 : ℝ) (988668711/327680000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov214 hρ hρr (by linarith) hc

theorem cov212 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450980959/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72549829/65536000 : ℝ) with hb | hb
  · exact ival (1450980959/1310720000 : ℝ) (72549829/65536000 : ℝ) (790938093/262144000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov213 hρ hρr (by linarith) hc

theorem cov211 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725482669/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450980959/1310720000 : ℝ) with hb | hb
  · exact ival (725482669/655360000 : ℝ) (1450980959/1310720000 : ℝ) (1977353043/655360000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov212 hρ hρr (by linarith) hc

theorem cov210 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450949717/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725482669/655360000 : ℝ) with hb | hb
  · exact ival (1450949717/1310720000 : ℝ) (725482669/655360000 : ℝ) (3954721707/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov211 hρ hρr (by linarith) hc

theorem cov209 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90683381/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450949717/1310720000 : ℝ) with hb | hb
  · exact ival (90683381/81920000 : ℝ) (1450949717/1310720000 : ℝ) (247171083/81920000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov210 hρ hρr (by linarith) hc

theorem cov208 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (58036739/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90683381/81920000 : ℝ) with hb | hb
  · exact ival (58036739/52428800 : ℝ) (90683381/81920000 : ℝ) (3954752949/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov209 hρ hρr (by linarith) hc

theorem cov207 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725451427/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (58036739/52428800 : ℝ) with hb | hb
  · exact ival (725451427/655360000 : ℝ) (58036739/52428800 : ℝ) (395476857/131072000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov208 hρ hρr (by linarith) hc

theorem cov206 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450887233/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725451427/655360000 : ℝ) with hb | hb
  · exact ival (1450887233/1310720000 : ℝ) (725451427/655360000 : ℝ) (3954784191/1310720000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov207 hρ hρr (by linarith) hc

theorem cov205 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362717903/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450887233/1310720000 : ℝ) with hb | hb
  · exact ival (362717903/327680000 : ℝ) (1450887233/1310720000 : ℝ) (988699953/327680000 : ℝ) (567/512 : ℝ) (1545/512 : ℝ) (255086697/2500000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg2.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov206 hρ hρr (by linarith) hc

theorem cov204 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450855991/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362717903/327680000 : ℝ) with hb | hb
  · exact ival (1450855991/1310720000 : ℝ) (362717903/327680000 : ℝ) (3954815433/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov205 hρ hρr (by linarith) hc

theorem cov203 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145084037/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450855991/1310720000 : ℝ) with hb | hb
  · exact ival (145084037/131072000 : ℝ) (1450855991/1310720000 : ℝ) (1977415527/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov204 hρ hρr (by linarith) hc

theorem cov202 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450824749/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145084037/131072000 : ℝ) with hb | hb
  · exact ival (1450824749/1310720000 : ℝ) (145084037/131072000 : ℝ) (158193867/52428800 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov203 hρ hρr (by linarith) hc

theorem cov201 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181351141/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450824749/1310720000 : ℝ) with hb | hb
  · exact ival (181351141/163840000 : ℝ) (1450824749/1310720000 : ℝ) (494357787/163840000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov202 hρ hρr (by linarith) hc

theorem cov200 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450793507/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181351141/163840000 : ℝ) with hb | hb
  · exact ival (1450793507/1310720000 : ℝ) (181351141/163840000 : ℝ) (3954877917/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov201 hρ hρr (by linarith) hc

theorem cov199 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725388943/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450793507/1310720000 : ℝ) with hb | hb
  · exact ival (725388943/655360000 : ℝ) (1450793507/1310720000 : ℝ) (1977446769/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov200 hρ hρr (by linarith) hc

theorem cov198 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290152453/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725388943/655360000 : ℝ) with hb | hb
  · exact ival (290152453/262144000 : ℝ) (725388943/655360000 : ℝ) (3954909159/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov199 hρ hρr (by linarith) hc

theorem cov197 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362686661/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290152453/262144000 : ℝ) with hb | hb
  · exact ival (362686661/327680000 : ℝ) (290152453/262144000 : ℝ) (197746239/65536000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov198 hρ hρr (by linarith) hc

theorem cov196 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450731023/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362686661/327680000 : ℝ) with hb | hb
  · exact ival (1450731023/1310720000 : ℝ) (362686661/327680000 : ℝ) (3954940401/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov197 hρ hρr (by linarith) hc

theorem cov195 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725357701/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450731023/1310720000 : ℝ) with hb | hb
  · exact ival (725357701/655360000 : ℝ) (1450731023/1310720000 : ℝ) (1977478011/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov196 hρ hρr (by linarith) hc

theorem cov194 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450699781/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725357701/655360000 : ℝ) with hb | hb
  · exact ival (1450699781/1310720000 : ℝ) (725357701/655360000 : ℝ) (3954971643/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov195 hρ hρr (by linarith) hc

theorem cov193 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1133347/1024000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450699781/1310720000 : ℝ) with hb | hb
  · exact ival (1133347/1024000 : ℝ) (1450699781/1310720000 : ℝ) (15449169/5120000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov194 hρ hρr (by linarith) hc

theorem cov192 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450668539/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1133347/1024000 : ℝ) with hb | hb
  · exact ival (1450668539/1310720000 : ℝ) (1133347/1024000 : ℝ) (791000577/262144000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov193 hρ hρr (by linarith) hc

theorem cov191 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725326459/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450668539/1310720000 : ℝ) with hb | hb
  · exact ival (725326459/655360000 : ℝ) (1450668539/1310720000 : ℝ) (1977509253/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov192 hρ hρr (by linarith) hc

theorem cov190 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450637297/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725326459/655360000 : ℝ) with hb | hb
  · exact ival (1450637297/1310720000 : ℝ) (725326459/655360000 : ℝ) (3955034127/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov191 hρ hρr (by linarith) hc

theorem cov189 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362655419/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450637297/1310720000 : ℝ) with hb | hb
  · exact ival (362655419/327680000 : ℝ) (1450637297/1310720000 : ℝ) (988762437/327680000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov190 hρ hρr (by linarith) hc

theorem cov188 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290121211/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362655419/327680000 : ℝ) with hb | hb
  · exact ival (290121211/262144000 : ℝ) (362655419/327680000 : ℝ) (3955065369/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov189 hρ hρr (by linarith) hc

theorem cov187 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725295217/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290121211/262144000 : ℝ) with hb | hb
  · exact ival (725295217/655360000 : ℝ) (290121211/262144000 : ℝ) (395508099/131072000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov188 hρ hρr (by linarith) hc

theorem cov186 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450574813/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725295217/655360000 : ℝ) with hb | hb
  · exact ival (1450574813/1310720000 : ℝ) (725295217/655360000 : ℝ) (3955096611/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov187 hρ hρr (by linarith) hc

theorem cov185 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181319899/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450574813/1310720000 : ℝ) with hb | hb
  · exact ival (181319899/163840000 : ℝ) (1450574813/1310720000 : ℝ) (494389029/163840000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov186 hρ hρr (by linarith) hc

theorem cov184 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450543571/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181319899/163840000 : ℝ) with hb | hb
  · exact ival (1450543571/1310720000 : ℝ) (181319899/163840000 : ℝ) (3955127853/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov185 hρ hρr (by linarith) hc

theorem cov183 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (29010559/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450543571/1310720000 : ℝ) with hb | hb
  · exact ival (29010559/26214400 : ℝ) (1450543571/1310720000 : ℝ) (1977571737/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov184 hρ hρr (by linarith) hc

theorem cov182 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450512329/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (29010559/26214400 : ℝ) with hb | hb
  · exact ival (1450512329/1310720000 : ℝ) (29010559/26214400 : ℝ) (791031819/262144000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov183 hρ hρr (by linarith) hc

theorem cov181 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362624177/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450512329/1310720000 : ℝ) with hb | hb
  · exact ival (362624177/327680000 : ℝ) (1450512329/1310720000 : ℝ) (988793679/327680000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov182 hρ hρr (by linarith) hc

theorem cov180 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450481087/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362624177/327680000 : ℝ) with hb | hb
  · exact ival (1450481087/1310720000 : ℝ) (362624177/327680000 : ℝ) (3955190337/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov181 hρ hρr (by linarith) hc

theorem cov179 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725232733/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450481087/1310720000 : ℝ) with hb | hb
  · exact ival (725232733/655360000 : ℝ) (1450481087/1310720000 : ℝ) (1977602979/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov180 hρ hρr (by linarith) hc

theorem cov178 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290089969/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725232733/655360000 : ℝ) with hb | hb
  · exact ival (290089969/262144000 : ℝ) (725232733/655360000 : ℝ) (3955221579/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov179 hρ hρr (by linarith) hc

theorem cov177 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90652139/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290089969/262144000 : ℝ) with hb | hb
  · exact ival (90652139/81920000 : ℝ) (290089969/262144000 : ℝ) (9888093/3276800 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov178 hρ hρr (by linarith) hc

theorem cov176 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450418603/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90652139/81920000 : ℝ) with hb | hb
  · exact ival (1450418603/1310720000 : ℝ) (90652139/81920000 : ℝ) (3955252821/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov177 hρ hρr (by linarith) hc

theorem cov175 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725201491/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450418603/1310720000 : ℝ) with hb | hb
  · exact ival (725201491/655360000 : ℝ) (1450418603/1310720000 : ℝ) (1977634221/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov176 hρ hρr (by linarith) hc

theorem cov174 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450387361/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725201491/655360000 : ℝ) with hb | hb
  · exact ival (1450387361/1310720000 : ℝ) (725201491/655360000 : ℝ) (3955284063/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov175 hρ hρr (by linarith) hc

theorem cov173 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72518587/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450387361/1310720000 : ℝ) with hb | hb
  · exact ival (72518587/65536000 : ℝ) (1450387361/1310720000 : ℝ) (988824921/327680000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov174 hρ hρr (by linarith) hc

theorem cov172 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450356119/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72518587/65536000 : ℝ) with hb | hb
  · exact ival (1450356119/1310720000 : ℝ) (72518587/65536000 : ℝ) (791063061/262144000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov173 hρ hρr (by linarith) hc

theorem cov171 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725170249/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450356119/1310720000 : ℝ) with hb | hb
  · exact ival (725170249/655360000 : ℝ) (1450356119/1310720000 : ℝ) (1977665463/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov172 hρ hρr (by linarith) hc

theorem cov170 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450324877/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725170249/655360000 : ℝ) with hb | hb
  · exact ival (1450324877/1310720000 : ℝ) (725170249/655360000 : ℝ) (3955346547/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov171 hρ hρr (by linarith) hc

theorem cov169 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181288657/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450324877/1310720000 : ℝ) with hb | hb
  · exact ival (181288657/163840000 : ℝ) (1450324877/1310720000 : ℝ) (494420271/163840000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov170 hρ hρr (by linarith) hc

theorem cov168 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (290058727/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181288657/163840000 : ℝ) with hb | hb
  · exact ival (290058727/262144000 : ℝ) (181288657/163840000 : ℝ) (3955377789/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov169 hρ hρr (by linarith) hc

theorem cov167 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725139007/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (290058727/262144000 : ℝ) with hb | hb
  · exact ival (725139007/655360000 : ℝ) (290058727/262144000 : ℝ) (395539341/131072000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov168 hρ hρr (by linarith) hc

theorem cov166 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450262393/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725139007/655360000 : ℝ) with hb | hb
  · exact ival (1450262393/1310720000 : ℝ) (725139007/655360000 : ℝ) (3955409031/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov167 hρ hρr (by linarith) hc

theorem cov165 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362561693/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450262393/1310720000 : ℝ) with hb | hb
  · exact ival (362561693/327680000 : ℝ) (1450262393/1310720000 : ℝ) (988856163/327680000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov166 hρ hρr (by linarith) hc

theorem cov164 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450231151/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362561693/327680000 : ℝ) with hb | hb
  · exact ival (1450231151/1310720000 : ℝ) (362561693/327680000 : ℝ) (3955440273/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov165 hρ hρr (by linarith) hc

theorem cov163 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (145021553/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450231151/1310720000 : ℝ) with hb | hb
  · exact ival (145021553/131072000 : ℝ) (1450231151/1310720000 : ℝ) (1977727947/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov164 hρ hρr (by linarith) hc

theorem cov162 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450199909/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (145021553/131072000 : ℝ) with hb | hb
  · exact ival (1450199909/1310720000 : ℝ) (145021553/131072000 : ℝ) (791094303/262144000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov163 hρ hρr (by linarith) hc

theorem cov161 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45318259/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450199909/1310720000 : ℝ) with hb | hb
  · exact ival (45318259/40960000 : ℝ) (1450199909/1310720000 : ℝ) (123608973/40960000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov162 hρ hρr (by linarith) hc

theorem cov160 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450168667/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45318259/40960000 : ℝ) with hb | hb
  · exact ival (1450168667/1310720000 : ℝ) (45318259/40960000 : ℝ) (3955502757/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov161 hρ hρr (by linarith) hc

theorem cov159 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725076523/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450168667/1310720000 : ℝ) with hb | hb
  · exact ival (725076523/655360000 : ℝ) (1450168667/1310720000 : ℝ) (1977759189/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov160 hρ hρr (by linarith) hc

theorem cov158 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (58005497/52428800 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725076523/655360000 : ℝ) with hb | hb
  · exact ival (58005497/52428800 : ℝ) (725076523/655360000 : ℝ) (3955533999/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov159 hρ hρr (by linarith) hc

theorem cov157 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362530451/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (58005497/52428800 : ℝ) with hb | hb
  · exact ival (362530451/327680000 : ℝ) (58005497/52428800 : ℝ) (197777481/65536000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov158 hρ hρr (by linarith) hc

theorem cov156 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450106183/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362530451/327680000 : ℝ) with hb | hb
  · exact ival (1450106183/1310720000 : ℝ) (362530451/327680000 : ℝ) (3955565241/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov157 hρ hρr (by linarith) hc

theorem cov155 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725045281/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450106183/1310720000 : ℝ) with hb | hb
  · exact ival (725045281/655360000 : ℝ) (1450106183/1310720000 : ℝ) (1977790431/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov156 hρ hρr (by linarith) hc

theorem cov154 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450074941/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725045281/655360000 : ℝ) with hb | hb
  · exact ival (1450074941/1310720000 : ℝ) (725045281/655360000 : ℝ) (3955596483/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov155 hρ hρr (by linarith) hc

theorem cov153 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (36251483/32768000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450074941/1310720000 : ℝ) with hb | hb
  · exact ival (36251483/32768000 : ℝ) (1450074941/1310720000 : ℝ) (494451513/163840000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov154 hρ hρr (by linarith) hc

theorem cov152 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450043699/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (36251483/32768000 : ℝ) with hb | hb
  · exact ival (1450043699/1310720000 : ℝ) (36251483/32768000 : ℝ) (158225109/52428800 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov153 hρ hρr (by linarith) hc

theorem cov151 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (725014039/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450043699/1310720000 : ℝ) with hb | hb
  · exact ival (725014039/655360000 : ℝ) (1450043699/1310720000 : ℝ) (1977821673/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov152 hρ hρr (by linarith) hc

theorem cov150 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1450012457/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (725014039/655360000 : ℝ) with hb | hb
  · exact ival (1450012457/1310720000 : ℝ) (725014039/655360000 : ℝ) (3955658967/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov151 hρ hρr (by linarith) hc

theorem cov149 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2900009293/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1450012457/1310720000 : ℝ) with hb | hb
  · exact ival (2900009293/2621440000 : ℝ) (1450012457/1310720000 : ℝ) (1582266711/524288000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov150 hρ hρr (by linarith) hc

theorem cov148 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362499209/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2900009293/2621440000 : ℝ) with hb | hb
  · exact ival (362499209/327680000 : ℝ) (2900009293/2621440000 : ℝ) (988918647/327680000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov149 hρ hρr (by linarith) hc

theorem cov147 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899978051/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362499209/327680000 : ℝ) with hb | hb
  · exact ival (2899978051/2621440000 : ℝ) (362499209/327680000 : ℝ) (7911364797/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov148 hρ hρr (by linarith) hc

theorem cov146 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289996243/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899978051/2621440000 : ℝ) with hb | hb
  · exact ival (289996243/262144000 : ℝ) (2899978051/2621440000 : ℝ) (3955690209/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov147 hρ hρr (by linarith) hc

theorem cov145 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899946809/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289996243/262144000 : ℝ) with hb | hb
  · exact ival (2899946809/2621440000 : ℝ) (289996243/262144000 : ℝ) (7911396039/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov146 hρ hρr (by linarith) hc

theorem cov144 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724982797/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899946809/2621440000 : ℝ) with hb | hb
  · exact ival (724982797/655360000 : ℝ) (2899946809/2621440000 : ℝ) (395570583/131072000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov145 hρ hρr (by linarith) hc

theorem cov143 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899915567/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724982797/655360000 : ℝ) with hb | hb
  · exact ival (2899915567/2621440000 : ℝ) (724982797/655360000 : ℝ) (7911427281/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov144 hρ hρr (by linarith) hc

theorem cov142 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449949973/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899915567/2621440000 : ℝ) with hb | hb
  · exact ival (1449949973/1310720000 : ℝ) (2899915567/2621440000 : ℝ) (3955721451/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov143 hρ hρr (by linarith) hc

theorem cov141 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115995373/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449949973/1310720000 : ℝ) with hb | hb
  · exact ival (115995373/104857600 : ℝ) (1449949973/1310720000 : ℝ) (7911458523/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov142 hρ hρr (by linarith) hc

theorem cov140 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90620897/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115995373/104857600 : ℝ) with hb | hb
  · exact ival (90620897/81920000 : ℝ) (115995373/104857600 : ℝ) (247233567/81920000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov141 hρ hρr (by linarith) hc

theorem cov139 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899853083/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90620897/81920000 : ℝ) with hb | hb
  · exact ival (2899853083/2621440000 : ℝ) (90620897/81920000 : ℝ) (1582297953/524288000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov140 hρ hρr (by linarith) hc

theorem cov138 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449918731/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899853083/2621440000 : ℝ) with hb | hb
  · exact ival (1449918731/1310720000 : ℝ) (2899853083/2621440000 : ℝ) (3955752693/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov139 hρ hρr (by linarith) hc

theorem cov137 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899821841/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449918731/1310720000 : ℝ) with hb | hb
  · exact ival (2899821841/2621440000 : ℝ) (1449918731/1310720000 : ℝ) (7911521007/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov138 hρ hρr (by linarith) hc

theorem cov136 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144990311/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899821841/2621440000 : ℝ) with hb | hb
  · exact ival (144990311/131072000 : ℝ) (2899821841/2621440000 : ℝ) (1977884157/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov137 hρ hρr (by linarith) hc

theorem cov135 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899790599/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144990311/131072000 : ℝ) with hb | hb
  · exact ival (2899790599/2621440000 : ℝ) (144990311/131072000 : ℝ) (7911552249/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov136 hρ hρr (by linarith) hc

theorem cov134 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449887489/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899790599/2621440000 : ℝ) with hb | hb
  · exact ival (1449887489/1310720000 : ℝ) (2899790599/2621440000 : ℝ) (791156787/262144000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov135 hρ hρr (by linarith) hc

theorem cov133 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899759357/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449887489/1310720000 : ℝ) with hb | hb
  · exact ival (2899759357/2621440000 : ℝ) (1449887489/1310720000 : ℝ) (7911583491/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov134 hρ hρr (by linarith) hc

theorem cov132 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362467967/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899759357/2621440000 : ℝ) with hb | hb
  · exact ival (362467967/327680000 : ℝ) (2899759357/2621440000 : ℝ) (988949889/327680000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov133 hρ hρr (by linarith) hc

theorem cov131 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579945623/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362467967/327680000 : ℝ) with hb | hb
  · exact ival (579945623/524288000 : ℝ) (362467967/327680000 : ℝ) (7911614733/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov132 hρ hρr (by linarith) hc

theorem cov130 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449856247/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579945623/524288000 : ℝ) with hb | hb
  · exact ival (1449856247/1310720000 : ℝ) (579945623/524288000 : ℝ) (3955815177/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov131 hρ hρr (by linarith) hc

theorem cov129 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899696873/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449856247/1310720000 : ℝ) with hb | hb
  · exact ival (2899696873/2621440000 : ℝ) (1449856247/1310720000 : ℝ) (316465839/104857600 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov130 hρ hρr (by linarith) hc

theorem cov128 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724920313/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899696873/2621440000 : ℝ) with hb | hb
  · exact ival (724920313/655360000 : ℝ) (2899696873/2621440000 : ℝ) (1977915399/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov129 hρ hρr (by linarith) hc

theorem cov127 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899665631/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724920313/655360000 : ℝ) with hb | hb
  · exact ival (2899665631/2621440000 : ℝ) (724920313/655360000 : ℝ) (7911677217/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov128 hρ hρr (by linarith) hc

theorem cov126 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289965001/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899665631/2621440000 : ℝ) with hb | hb
  · exact ival (289965001/262144000 : ℝ) (2899665631/2621440000 : ℝ) (3955846419/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov127 hρ hρr (by linarith) hc

theorem cov125 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899634389/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289965001/262144000 : ℝ) with hb | hb
  · exact ival (2899634389/2621440000 : ℝ) (289965001/262144000 : ℝ) (7911708459/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov126 hρ hρr (by linarith) hc

theorem cov124 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181226173/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899634389/2621440000 : ℝ) with hb | hb
  · exact ival (181226173/163840000 : ℝ) (2899634389/2621440000 : ℝ) (98896551/32768000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov125 hρ hρr (by linarith) hc

theorem cov123 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899603147/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181226173/163840000 : ℝ) with hb | hb
  · exact ival (2899603147/2621440000 : ℝ) (181226173/163840000 : ℝ) (7911739701/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov124 hρ hρr (by linarith) hc

theorem cov122 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449793763/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899603147/2621440000 : ℝ) with hb | hb
  · exact ival (1449793763/1310720000 : ℝ) (2899603147/2621440000 : ℝ) (3955877661/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov123 hρ hρr (by linarith) hc

theorem cov121 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579914381/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449793763/1310720000 : ℝ) with hb | hb
  · exact ival (579914381/524288000 : ℝ) (1449793763/1310720000 : ℝ) (7911770943/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov122 hρ hρr (by linarith) hc

theorem cov120 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724889071/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579914381/524288000 : ℝ) with hb | hb
  · exact ival (724889071/655360000 : ℝ) (579914381/524288000 : ℝ) (1977946641/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov121 hρ hρr (by linarith) hc

theorem cov119 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899540663/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724889071/655360000 : ℝ) with hb | hb
  · exact ival (2899540663/2621440000 : ℝ) (724889071/655360000 : ℝ) (1582360437/524288000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov120 hρ hρr (by linarith) hc

theorem cov118 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449762521/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899540663/2621440000 : ℝ) with hb | hb
  · exact ival (1449762521/1310720000 : ℝ) (2899540663/2621440000 : ℝ) (3955908903/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov119 hρ hρr (by linarith) hc

theorem cov117 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899509421/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449762521/1310720000 : ℝ) with hb | hb
  · exact ival (2899509421/2621440000 : ℝ) (1449762521/1310720000 : ℝ) (7911833427/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov118 hρ hρr (by linarith) hc

theorem cov116 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (14497469/13107200 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899509421/2621440000 : ℝ) with hb | hb
  · exact ival (14497469/13107200 : ℝ) (2899509421/2621440000 : ℝ) (988981131/327680000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov117 hρ hρr (by linarith) hc

theorem cov115 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899478179/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (14497469/13107200 : ℝ) with hb | hb
  · exact ival (2899478179/2621440000 : ℝ) (14497469/13107200 : ℝ) (7911864669/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov116 hρ hρr (by linarith) hc

theorem cov114 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449731279/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899478179/2621440000 : ℝ) with hb | hb
  · exact ival (1449731279/1310720000 : ℝ) (2899478179/2621440000 : ℝ) (791188029/262144000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov115 hρ hρr (by linarith) hc

theorem cov113 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899446937/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449731279/1310720000 : ℝ) with hb | hb
  · exact ival (2899446937/2621440000 : ℝ) (1449731279/1310720000 : ℝ) (7911895911/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov114 hρ hρr (by linarith) hc

theorem cov112 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724857829/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899446937/2621440000 : ℝ) with hb | hb
  · exact ival (724857829/655360000 : ℝ) (2899446937/2621440000 : ℝ) (1977977883/655360000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov113 hρ hρr (by linarith) hc

theorem cov111 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579883139/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724857829/655360000 : ℝ) with hb | hb
  · exact ival (579883139/524288000 : ℝ) (724857829/655360000 : ℝ) (7911927153/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov112 hρ hρr (by linarith) hc

theorem cov110 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449700037/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579883139/524288000 : ℝ) with hb | hb
  · exact ival (1449700037/1310720000 : ℝ) (579883139/524288000 : ℝ) (3955971387/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov111 hρ hρr (by linarith) hc

theorem cov109 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899384453/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449700037/1310720000 : ℝ) with hb | hb
  · exact ival (2899384453/2621440000 : ℝ) (1449700037/1310720000 : ℝ) (1582391679/524288000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov110 hρ hρr (by linarith) hc

theorem cov108 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (22651319/20480000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899384453/2621440000 : ℝ) with hb | hb
  · exact ival (22651319/20480000 : ℝ) (2899384453/2621440000 : ℝ) (61812297/20480000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov109 hρ hρr (by linarith) hc

theorem cov107 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899353211/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (22651319/20480000 : ℝ) with hb | hb
  · exact ival (2899353211/2621440000 : ℝ) (22651319/20480000 : ℝ) (7911989637/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov108 hρ hρr (by linarith) hc

theorem cov106 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289933759/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899353211/2621440000 : ℝ) with hb | hb
  · exact ival (289933759/262144000 : ℝ) (2899353211/2621440000 : ℝ) (3956002629/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov107 hρ hρr (by linarith) hc

theorem cov105 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899321969/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289933759/262144000 : ℝ) with hb | hb
  · exact ival (2899321969/2621440000 : ℝ) (289933759/262144000 : ℝ) (7912020879/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov106 hρ hρr (by linarith) hc

theorem cov104 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724826587/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899321969/2621440000 : ℝ) with hb | hb
  · exact ival (724826587/655360000 : ℝ) (2899321969/2621440000 : ℝ) (15824073/5242880 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov105 hρ hρr (by linarith) hc

theorem cov103 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899290727/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724826587/655360000 : ℝ) with hb | hb
  · exact ival (2899290727/2621440000 : ℝ) (724826587/655360000 : ℝ) (7912052121/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov104 hρ hρr (by linarith) hc

theorem cov102 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449637553/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899290727/2621440000 : ℝ) with hb | hb
  · exact ival (1449637553/1310720000 : ℝ) (2899290727/2621440000 : ℝ) (3956033871/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov103 hρ hρr (by linarith) hc

theorem cov101 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579851897/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449637553/1310720000 : ℝ) with hb | hb
  · exact ival (579851897/524288000 : ℝ) (1449637553/1310720000 : ℝ) (7912083363/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov102 hρ hρr (by linarith) hc

theorem cov100 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362405483/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579851897/524288000 : ℝ) with hb | hb
  · exact ival (362405483/327680000 : ℝ) (579851897/524288000 : ℝ) (989012373/327680000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov101 hρ hρr (by linarith) hc

theorem cov99 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899228243/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362405483/327680000 : ℝ) with hb | hb
  · exact ival (2899228243/2621440000 : ℝ) (362405483/327680000 : ℝ) (1582422921/524288000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov100 hρ hρr (by linarith) hc

theorem cov98 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449606311/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899228243/2621440000 : ℝ) with hb | hb
  · exact ival (1449606311/1310720000 : ℝ) (2899228243/2621440000 : ℝ) (3956065113/1310720000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov99 hρ hρr (by linarith) hc

theorem cov97 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899197001/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449606311/1310720000 : ℝ) with hb | hb
  · exact ival (2899197001/2621440000 : ℝ) (1449606311/1310720000 : ℝ) (7912145847/2621440000 : ℝ) (1133/1024 : ℝ) (1545/512 : ℝ) (202304911/2000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg1.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov98 hρ hρr (by linarith) hc

theorem cov96 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144959069/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899197001/2621440000 : ℝ) with hb | hb
  · exact ival (144959069/131072000 : ℝ) (2899197001/2621440000 : ℝ) (1978040367/655360000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov97 hρ hρr (by linarith) hc

theorem cov95 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899165759/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144959069/131072000 : ℝ) with hb | hb
  · exact ival (2899165759/2621440000 : ℝ) (144959069/131072000 : ℝ) (7912177089/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov96 hρ hρr (by linarith) hc

theorem cov94 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449575069/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899165759/2621440000 : ℝ) with hb | hb
  · exact ival (1449575069/1310720000 : ℝ) (2899165759/2621440000 : ℝ) (791219271/262144000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov95 hρ hρr (by linarith) hc

theorem cov93 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899134517/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449575069/1310720000 : ℝ) with hb | hb
  · exact ival (2899134517/2621440000 : ℝ) (1449575069/1310720000 : ℝ) (7912208331/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov94 hρ hρr (by linarith) hc

theorem cov92 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181194931/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899134517/2621440000 : ℝ) with hb | hb
  · exact ival (181194931/163840000 : ℝ) (2899134517/2621440000 : ℝ) (494513997/163840000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov93 hρ hρr (by linarith) hc

theorem cov91 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115964131/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181194931/163840000 : ℝ) with hb | hb
  · exact ival (115964131/104857600 : ℝ) (181194931/163840000 : ℝ) (7912239573/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov92 hρ hρr (by linarith) hc

theorem cov90 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449543827/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115964131/104857600 : ℝ) with hb | hb
  · exact ival (1449543827/1310720000 : ℝ) (115964131/104857600 : ℝ) (3956127597/1310720000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov91 hρ hρr (by linarith) hc

theorem cov89 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899072033/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449543827/1310720000 : ℝ) with hb | hb
  · exact ival (2899072033/2621440000 : ℝ) (1449543827/1310720000 : ℝ) (1582454163/524288000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov90 hρ hρr (by linarith) hc

theorem cov88 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724764103/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899072033/2621440000 : ℝ) with hb | hb
  · exact ival (724764103/655360000 : ℝ) (2899072033/2621440000 : ℝ) (1978071609/655360000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov89 hρ hρr (by linarith) hc

theorem cov87 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899040791/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724764103/655360000 : ℝ) with hb | hb
  · exact ival (2899040791/2621440000 : ℝ) (724764103/655360000 : ℝ) (7912302057/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov88 hρ hρr (by linarith) hc

theorem cov86 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289902517/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899040791/2621440000 : ℝ) with hb | hb
  · exact ival (289902517/262144000 : ℝ) (2899040791/2621440000 : ℝ) (3956158839/1310720000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov87 hρ hρr (by linarith) hc

theorem cov85 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2899009549/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289902517/262144000 : ℝ) with hb | hb
  · exact ival (2899009549/2621440000 : ℝ) (289902517/262144000 : ℝ) (7912333299/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov86 hρ hρr (by linarith) hc

theorem cov84 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362374241/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2899009549/2621440000 : ℝ) with hb | hb
  · exact ival (362374241/327680000 : ℝ) (2899009549/2621440000 : ℝ) (197808723/65536000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov85 hρ hρr (by linarith) hc

theorem cov83 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898978307/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362374241/327680000 : ℝ) with hb | hb
  · exact ival (2898978307/2621440000 : ℝ) (362374241/327680000 : ℝ) (7912364541/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov84 hρ hρr (by linarith) hc

theorem cov82 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449481343/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898978307/2621440000 : ℝ) with hb | hb
  · exact ival (1449481343/1310720000 : ℝ) (2898978307/2621440000 : ℝ) (3956190081/1310720000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov83 hρ hρr (by linarith) hc

theorem cov81 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579789413/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449481343/1310720000 : ℝ) with hb | hb
  · exact ival (579789413/524288000 : ℝ) (1449481343/1310720000 : ℝ) (7912395783/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov82 hρ hρr (by linarith) hc

theorem cov80 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724732861/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579789413/524288000 : ℝ) with hb | hb
  · exact ival (724732861/655360000 : ℝ) (579789413/524288000 : ℝ) (1978102851/655360000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov81 hρ hρr (by linarith) hc

theorem cov79 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898915823/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724732861/655360000 : ℝ) with hb | hb
  · exact ival (2898915823/2621440000 : ℝ) (724732861/655360000 : ℝ) (316497081/104857600 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov80 hρ hρr (by linarith) hc

theorem cov78 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449450101/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898915823/2621440000 : ℝ) with hb | hb
  · exact ival (1449450101/1310720000 : ℝ) (2898915823/2621440000 : ℝ) (3956221323/1310720000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov79 hρ hρr (by linarith) hc

theorem cov77 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898884581/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449450101/1310720000 : ℝ) with hb | hb
  · exact ival (2898884581/2621440000 : ℝ) (1449450101/1310720000 : ℝ) (7912458267/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov78 hρ hρr (by linarith) hc

theorem cov76 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (18117931/16384000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898884581/2621440000 : ℝ) with hb | hb
  · exact ival (18117931/16384000 : ℝ) (2898884581/2621440000 : ℝ) (247264809/81920000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov77 hρ hρr (by linarith) hc

theorem cov75 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898853339/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (18117931/16384000 : ℝ) with hb | hb
  · exact ival (2898853339/2621440000 : ℝ) (18117931/16384000 : ℝ) (7912489509/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov76 hρ hρr (by linarith) hc

theorem cov74 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449418859/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898853339/2621440000 : ℝ) with hb | hb
  · exact ival (1449418859/1310720000 : ℝ) (2898853339/2621440000 : ℝ) (791250513/262144000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov75 hρ hρr (by linarith) hc

theorem cov73 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898822097/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449418859/1310720000 : ℝ) with hb | hb
  · exact ival (2898822097/2621440000 : ℝ) (1449418859/1310720000 : ℝ) (7912520751/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov74 hρ hρr (by linarith) hc

theorem cov72 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724701619/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898822097/2621440000 : ℝ) with hb | hb
  · exact ival (724701619/655360000 : ℝ) (2898822097/2621440000 : ℝ) (1978134093/655360000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov73 hρ hρr (by linarith) hc

theorem cov71 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579758171/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724701619/655360000 : ℝ) with hb | hb
  · exact ival (579758171/524288000 : ℝ) (724701619/655360000 : ℝ) (7912551993/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov72 hρ hρr (by linarith) hc

theorem cov70 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449387617/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579758171/524288000 : ℝ) with hb | hb
  · exact ival (1449387617/1310720000 : ℝ) (579758171/524288000 : ℝ) (3956283807/1310720000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov71 hρ hρr (by linarith) hc

theorem cov69 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898759613/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449387617/1310720000 : ℝ) with hb | hb
  · exact ival (2898759613/2621440000 : ℝ) (1449387617/1310720000 : ℝ) (1582516647/524288000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov70 hρ hρr (by linarith) hc

theorem cov68 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362342999/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898759613/2621440000 : ℝ) with hb | hb
  · exact ival (362342999/327680000 : ℝ) (2898759613/2621440000 : ℝ) (989074857/327680000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov69 hρ hρr (by linarith) hc

theorem cov67 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898728371/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362342999/327680000 : ℝ) with hb | hb
  · exact ival (2898728371/2621440000 : ℝ) (362342999/327680000 : ℝ) (7912614477/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov68 hρ hρr (by linarith) hc

theorem cov66 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (11594851/10485760 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898728371/2621440000 : ℝ) with hb | hb
  · exact ival (11594851/10485760 : ℝ) (2898728371/2621440000 : ℝ) (3956315049/1310720000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov67 hρ hρr (by linarith) hc

theorem cov65 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898697129/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (11594851/10485760 : ℝ) with hb | hb
  · exact ival (2898697129/2621440000 : ℝ) (11594851/10485760 : ℝ) (7912645719/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov66 hρ hρr (by linarith) hc

theorem cov64 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724670377/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898697129/2621440000 : ℝ) with hb | hb
  · exact ival (724670377/655360000 : ℝ) (2898697129/2621440000 : ℝ) (395633067/131072000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov65 hρ hρr (by linarith) hc

theorem cov63 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898665887/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724670377/655360000 : ℝ) with hb | hb
  · exact ival (2898665887/2621440000 : ℝ) (724670377/655360000 : ℝ) (7912676961/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov64 hρ hρr (by linarith) hc

theorem cov62 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449325133/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898665887/2621440000 : ℝ) with hb | hb
  · exact ival (1449325133/1310720000 : ℝ) (2898665887/2621440000 : ℝ) (3956346291/1310720000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov63 hρ hρr (by linarith) hc

theorem cov61 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579726929/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449325133/1310720000 : ℝ) with hb | hb
  · exact ival (579726929/524288000 : ℝ) (1449325133/1310720000 : ℝ) (7912708203/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov62 hρ hρr (by linarith) hc

theorem cov60 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181163689/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579726929/524288000 : ℝ) with hb | hb
  · exact ival (181163689/163840000 : ℝ) (579726929/524288000 : ℝ) (494545239/163840000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov61 hρ hρr (by linarith) hc

theorem cov59 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898603403/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181163689/163840000 : ℝ) with hb | hb
  · exact ival (2898603403/2621440000 : ℝ) (181163689/163840000 : ℝ) (1582547889/524288000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov60 hρ hρr (by linarith) hc

theorem cov58 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449293891/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898603403/2621440000 : ℝ) with hb | hb
  · exact ival (1449293891/1310720000 : ℝ) (2898603403/2621440000 : ℝ) (3956377533/1310720000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov59 hρ hρr (by linarith) hc

theorem cov57 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898572161/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449293891/1310720000 : ℝ) with hb | hb
  · exact ival (2898572161/2621440000 : ℝ) (1449293891/1310720000 : ℝ) (7912770687/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov58 hρ hρr (by linarith) hc

theorem cov56 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (144927827/131072000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898572161/2621440000 : ℝ) with hb | hb
  · exact ival (144927827/131072000 : ℝ) (2898572161/2621440000 : ℝ) (1978196577/655360000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov57 hρ hρr (by linarith) hc

theorem cov55 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898540919/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (144927827/131072000 : ℝ) with hb | hb
  · exact ival (2898540919/2621440000 : ℝ) (144927827/131072000 : ℝ) (7912801929/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov56 hρ hρr (by linarith) hc

theorem cov54 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449262649/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898540919/2621440000 : ℝ) with hb | hb
  · exact ival (1449262649/1310720000 : ℝ) (2898540919/2621440000 : ℝ) (158256351/52428800 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov55 hρ hρr (by linarith) hc

theorem cov53 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898509677/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449262649/1310720000 : ℝ) with hb | hb
  · exact ival (2898509677/2621440000 : ℝ) (1449262649/1310720000 : ℝ) (7912833171/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov54 hρ hρr (by linarith) hc

theorem cov52 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362311757/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898509677/2621440000 : ℝ) with hb | hb
  · exact ival (362311757/327680000 : ℝ) (2898509677/2621440000 : ℝ) (989106099/327680000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov53 hρ hρr (by linarith) hc

theorem cov51 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579695687/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362311757/327680000 : ℝ) with hb | hb
  · exact ival (579695687/524288000 : ℝ) (362311757/327680000 : ℝ) (7912864413/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov52 hρ hρr (by linarith) hc

theorem cov50 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449231407/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579695687/524288000 : ℝ) with hb | hb
  · exact ival (1449231407/1310720000 : ℝ) (579695687/524288000 : ℝ) (3956440017/1310720000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov51 hρ hρr (by linarith) hc

theorem cov49 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898447193/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449231407/1310720000 : ℝ) with hb | hb
  · exact ival (2898447193/2621440000 : ℝ) (1449231407/1310720000 : ℝ) (1582579131/524288000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov50 hρ hρr (by linarith) hc

theorem cov48 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724607893/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898447193/2621440000 : ℝ) with hb | hb
  · exact ival (724607893/655360000 : ℝ) (2898447193/2621440000 : ℝ) (1978227819/655360000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov49 hρ hρr (by linarith) hc

theorem cov47 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898415951/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724607893/655360000 : ℝ) with hb | hb
  · exact ival (2898415951/2621440000 : ℝ) (724607893/655360000 : ℝ) (7912926897/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov48 hρ hρr (by linarith) hc

theorem cov46 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289840033/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898415951/2621440000 : ℝ) with hb | hb
  · exact ival (289840033/262144000 : ℝ) (2898415951/2621440000 : ℝ) (3956471259/1310720000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov47 hρ hρr (by linarith) hc

theorem cov45 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898384709/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289840033/262144000 : ℝ) with hb | hb
  · exact ival (2898384709/2621440000 : ℝ) (289840033/262144000 : ℝ) (7912958139/2621440000 : ℝ) (283/256 : ℝ) (1545/512 : ℝ) (1002694533/10000000000 : ℝ) (11044545637/10000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg5.1 (by norm_num) (by norm_num)
  · exact cov46 hρ hρr (by linarith) hc

theorem cov44 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (45287017/40960000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898384709/2621440000 : ℝ) with hb | hb
  · exact ival (45287017/40960000 : ℝ) (2898384709/2621440000 : ℝ) (24728043/8192000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov45 hρ hρr (by linarith) hc

theorem cov43 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898353467/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (45287017/40960000 : ℝ) with hb | hb
  · exact ival (2898353467/2621440000 : ℝ) (45287017/40960000 : ℝ) (7912989381/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov44 hρ hρr (by linarith) hc

theorem cov42 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449168923/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898353467/2621440000 : ℝ) with hb | hb
  · exact ival (1449168923/1310720000 : ℝ) (2898353467/2621440000 : ℝ) (3956502501/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov43 hρ hρr (by linarith) hc

theorem cov41 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (115932889/104857600 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449168923/1310720000 : ℝ) with hb | hb
  · exact ival (115932889/104857600 : ℝ) (1449168923/1310720000 : ℝ) (7913020623/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov42 hρ hρr (by linarith) hc

theorem cov40 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724576651/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (115932889/104857600 : ℝ) with hb | hb
  · exact ival (724576651/655360000 : ℝ) (115932889/104857600 : ℝ) (1978259061/655360000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov41 hρ hρr (by linarith) hc

theorem cov39 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898290983/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724576651/655360000 : ℝ) with hb | hb
  · exact ival (2898290983/2621440000 : ℝ) (724576651/655360000 : ℝ) (1582610373/524288000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov40 hρ hρr (by linarith) hc

theorem cov38 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449137681/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898290983/2621440000 : ℝ) with hb | hb
  · exact ival (1449137681/1310720000 : ℝ) (2898290983/2621440000 : ℝ) (3956533743/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov39 hρ hρr (by linarith) hc

theorem cov37 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898259741/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449137681/1310720000 : ℝ) with hb | hb
  · exact ival (2898259741/2621440000 : ℝ) (1449137681/1310720000 : ℝ) (7913083107/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov38 hρ hρr (by linarith) hc

theorem cov36 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (72456103/65536000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898259741/2621440000 : ℝ) with hb | hb
  · exact ival (72456103/65536000 : ℝ) (2898259741/2621440000 : ℝ) (989137341/327680000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov37 hρ hρr (by linarith) hc

theorem cov35 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898228499/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (72456103/65536000 : ℝ) with hb | hb
  · exact ival (2898228499/2621440000 : ℝ) (72456103/65536000 : ℝ) (7913114349/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov36 hρ hρr (by linarith) hc

theorem cov34 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449106439/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898228499/2621440000 : ℝ) with hb | hb
  · exact ival (1449106439/1310720000 : ℝ) (2898228499/2621440000 : ℝ) (791312997/262144000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov35 hρ hρr (by linarith) hc

theorem cov33 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898197257/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449106439/1310720000 : ℝ) with hb | hb
  · exact ival (2898197257/2621440000 : ℝ) (1449106439/1310720000 : ℝ) (7913145591/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov34 hρ hρr (by linarith) hc

theorem cov32 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724545409/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898197257/2621440000 : ℝ) with hb | hb
  · exact ival (724545409/655360000 : ℝ) (2898197257/2621440000 : ℝ) (1978290303/655360000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov33 hρ hρr (by linarith) hc

theorem cov31 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579633203/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724545409/655360000 : ℝ) with hb | hb
  · exact ival (579633203/524288000 : ℝ) (724545409/655360000 : ℝ) (7913176833/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov32 hρ hρr (by linarith) hc

theorem cov30 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449075197/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579633203/524288000 : ℝ) with hb | hb
  · exact ival (1449075197/1310720000 : ℝ) (579633203/524288000 : ℝ) (3956596227/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov31 hρ hρr (by linarith) hc

theorem cov29 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898134773/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449075197/1310720000 : ℝ) with hb | hb
  · exact ival (2898134773/2621440000 : ℝ) (1449075197/1310720000 : ℝ) (316528323/104857600 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov30 hρ hρr (by linarith) hc

theorem cov28 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (181132447/163840000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898134773/2621440000 : ℝ) with hb | hb
  · exact ival (181132447/163840000 : ℝ) (2898134773/2621440000 : ℝ) (494576481/163840000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov29 hρ hρr (by linarith) hc

theorem cov27 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898103531/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (181132447/163840000 : ℝ) with hb | hb
  · exact ival (2898103531/2621440000 : ℝ) (181132447/163840000 : ℝ) (7913239317/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov28 hρ hρr (by linarith) hc

theorem cov26 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289808791/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898103531/2621440000 : ℝ) with hb | hb
  · exact ival (289808791/262144000 : ℝ) (2898103531/2621440000 : ℝ) (3956627469/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov27 hρ hρr (by linarith) hc

theorem cov25 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898072289/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289808791/262144000 : ℝ) with hb | hb
  · exact ival (2898072289/2621440000 : ℝ) (289808791/262144000 : ℝ) (7913270559/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov26 hρ hρr (by linarith) hc

theorem cov24 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724514167/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898072289/2621440000 : ℝ) with hb | hb
  · exact ival (724514167/655360000 : ℝ) (2898072289/2621440000 : ℝ) (395664309/131072000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov25 hρ hρr (by linarith) hc

theorem cov23 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2898041047/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724514167/655360000 : ℝ) with hb | hb
  · exact ival (2898041047/2621440000 : ℝ) (724514167/655360000 : ℝ) (7913301801/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov24 hρ hρr (by linarith) hc

theorem cov22 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1449012713/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2898041047/2621440000 : ℝ) with hb | hb
  · exact ival (1449012713/1310720000 : ℝ) (2898041047/2621440000 : ℝ) (3956658711/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov23 hρ hρr (by linarith) hc

theorem cov21 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579601961/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1449012713/1310720000 : ℝ) with hb | hb
  · exact ival (579601961/524288000 : ℝ) (1449012713/1310720000 : ℝ) (7913333043/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov22 hρ hρr (by linarith) hc

theorem cov20 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362249273/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579601961/524288000 : ℝ) with hb | hb
  · exact ival (362249273/327680000 : ℝ) (579601961/524288000 : ℝ) (989168583/327680000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov21 hρ hρr (by linarith) hc

theorem cov19 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897978563/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362249273/327680000 : ℝ) with hb | hb
  · exact ival (2897978563/2621440000 : ℝ) (362249273/327680000 : ℝ) (1582672857/524288000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov20 hρ hρr (by linarith) hc

theorem cov18 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448981471/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897978563/2621440000 : ℝ) with hb | hb
  · exact ival (1448981471/1310720000 : ℝ) (2897978563/2621440000 : ℝ) (3956689953/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov19 hρ hρr (by linarith) hc

theorem cov17 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897947321/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448981471/1310720000 : ℝ) with hb | hb
  · exact ival (2897947321/2621440000 : ℝ) (1448981471/1310720000 : ℝ) (7913395527/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov18 hρ hρr (by linarith) hc

theorem cov16 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (28979317/26214400 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897947321/2621440000 : ℝ) with hb | hb
  · exact ival (28979317/26214400 : ℝ) (2897947321/2621440000 : ℝ) (1978352787/655360000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov17 hρ hρr (by linarith) hc

theorem cov15 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897916079/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (28979317/26214400 : ℝ) with hb | hb
  · exact ival (2897916079/2621440000 : ℝ) (28979317/26214400 : ℝ) (7913426769/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov16 hρ hρr (by linarith) hc

theorem cov14 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448950229/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897916079/2621440000 : ℝ) with hb | hb
  · exact ival (1448950229/1310720000 : ℝ) (2897916079/2621440000 : ℝ) (791344239/262144000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov15 hρ hρr (by linarith) hc

theorem cov13 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897884837/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448950229/1310720000 : ℝ) with hb | hb
  · exact ival (2897884837/2621440000 : ℝ) (1448950229/1310720000 : ℝ) (7913458011/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov14 hρ hρr (by linarith) hc

theorem cov12 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (90558413/81920000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897884837/2621440000 : ℝ) with hb | hb
  · exact ival (90558413/81920000 : ℝ) (2897884837/2621440000 : ℝ) (247296051/81920000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov13 hρ hρr (by linarith) hc

theorem cov11 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579570719/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (90558413/81920000 : ℝ) with hb | hb
  · exact ival (579570719/524288000 : ℝ) (90558413/81920000 : ℝ) (7913489253/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov12 hρ hρr (by linarith) hc

theorem cov10 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448918987/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579570719/524288000 : ℝ) with hb | hb
  · exact ival (1448918987/1310720000 : ℝ) (579570719/524288000 : ℝ) (3956752437/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov11 hρ hρr (by linarith) hc

theorem cov9 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897822353/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448918987/1310720000 : ℝ) with hb | hb
  · exact ival (2897822353/2621440000 : ℝ) (1448918987/1310720000 : ℝ) (1582704099/524288000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov10 hρ hρr (by linarith) hc

theorem cov8 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724451683/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897822353/2621440000 : ℝ) with hb | hb
  · exact ival (724451683/655360000 : ℝ) (2897822353/2621440000 : ℝ) (1978384029/655360000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov9 hρ hρr (by linarith) hc

theorem cov7 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897791111/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (724451683/655360000 : ℝ) with hb | hb
  · exact ival (2897791111/2621440000 : ℝ) (724451683/655360000 : ℝ) (7913551737/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov8 hρ hρr (by linarith) hc

theorem cov6 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (289777549/262144000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897791111/2621440000 : ℝ) with hb | hb
  · exact ival (289777549/262144000 : ℝ) (2897791111/2621440000 : ℝ) (3956783679/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov7 hρ hρr (by linarith) hc

theorem cov5 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897759869/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (289777549/262144000 : ℝ) with hb | hb
  · exact ival (2897759869/2621440000 : ℝ) (289777549/262144000 : ℝ) (7913582979/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov6 hρ hρr (by linarith) hc

theorem cov4 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (362218031/327680000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897759869/2621440000 : ℝ) with hb | hb
  · exact ival (362218031/327680000 : ℝ) (2897759869/2621440000 : ℝ) (39567993/13107200 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov5 hρ hρr (by linarith) hc

theorem cov3 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (2897728627/2621440000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (362218031/327680000 : ℝ) with hb | hb
  · exact ival (2897728627/2621440000 : ℝ) (362218031/327680000 : ℝ) (7913614221/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov4 hρ hρr (by linarith) hc

theorem cov2 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (1448856503/1310720000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (2897728627/2621440000 : ℝ) with hb | hb
  · exact ival (1448856503/1310720000 : ℝ) (2897728627/2621440000 : ℝ) (3956814921/1310720000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov3 hρ hρr (by linarith) hc

theorem cov1 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (579539477/524288000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (1448856503/1310720000 : ℝ) with hb | hb
  · exact ival (579539477/524288000 : ℝ) (1448856503/1310720000 : ℝ) (7913645463/2621440000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov2 hρ hρr (by linarith) hc

theorem cov0 {ρ r : ℝ} (hρ : 1 < ρ) (hρr : ρ < r) (ha : (724420441/655360000 : ℝ) ≤ ρ) (hc : ρ ≤ (36313967/32768000 : ℝ)) :
    (20621/5000 : ℝ) ≤ α ρ r := by
  rcases le_or_gt ρ (579539477/524288000 : ℝ) with hb | hb
  · exact ival (724420441/655360000 : ℝ) (579539477/524288000 : ℝ) (1978415271/655360000 : ℝ) (283/256 : ℝ) (773/256 : ℝ) (1002694533/10000000000 : ℝ) (2210203207/2000000000 : ℝ) hρ hρr (by norm_num) ha hb (by norm_num) (by norm_num) (by norm_num) (by norm_num) lg0.2 lg6.1 (by norm_num) (by norm_num)
  · exact cov1 hρ hρr (by linarith) hc

end L41

open L41

theorem solution : ∀ ρ r : ℝ, 1 < ρ → ρ < r → (724420441/655360000 : ℝ) ≤ ρ → ρ ≤ (36313967/32768000 : ℝ) →
    (4.1242 : ℝ) ≤ ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := by
  intro ρ r hρ hρr ha hb
  have := cov0 hρ hρr ha hb
  have e : (4.1242 : ℝ) = 20621 / 5000 := by norm_num
  rw [e]; exact this
