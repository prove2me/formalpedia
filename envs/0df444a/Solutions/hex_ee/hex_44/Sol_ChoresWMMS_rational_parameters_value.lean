-- Prove2me | solution 1 for ChoresWMMS.rational_parameters_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:25:32.547166+00:00
-- url     : https://prove2.me/submissions/19ebbefc-c5fa-4d73-8081-fb3196fa44cb

import Mathlib

open Real Finset

namespace ChoresWMMS.RPN

lemma log1p_bounds (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1) :
    u - u^2/2 + u^3/3 - u^4/4 + u^5/5 - u^6/6 - u^7/(1-u) ≤ Real.log (1 + u) ∧
    Real.log (1 + u) ≤ u - u^2/2 + u^3/3 - u^4/4 + u^5/5 - u^6/6 + u^7/(1-u) := by
  have hab : |(-u)| < 1 := by rw [abs_neg, abs_of_nonneg h0]; exact h1
  have h := abs_log_sub_add_sum_range_le hab 6
  rw [abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  obtain ⟨hl, hr⟩ := abs_le.mp h
  norm_num at hl hr
  constructor
  · ring_nf at hl hr ⊢; linarith
  · ring_nf at hl hr ⊢; linarith

lemma e_bounds : (363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20 ≤ Real.exp 1 ∧
    Real.exp 1 ≤ (363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20 := by
  have := Real.exp_one_near_20
  obtain ⟨h1, h2⟩ := abs_le.mp this
  constructor <;> linarith

/-- Lower bound on `log a` via `log a = 1 + log (a / e)`. -/
lemma log_lower (a u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1)
    (hau : (1 + u) * ((363916618873 / 133877442384 : ℝ) + 1 / 10 ^ 20) ≤ a) :
    1 + (u - u^2/2 + u^3/3 - u^4/4 + u^5/5 - u^6/6 - u^7/(1-u)) ≤ Real.log a := by
  have he := e_bounds.2
  have hepos := Real.exp_pos 1
  have hu1 : 0 < 1 + u := by linarith
  have hle : 1 + u ≤ a / Real.exp 1 := by
    rw [le_div_iff₀ hepos]
    have := mul_le_mul_of_nonneg_left he hu1.le
    linarith
  have ha : 0 < a / Real.exp 1 := lt_of_lt_of_le hu1 hle
  have hapos : 0 < a := by
    have := div_pos_iff.mp ha
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith
  have hlog : Real.log (1 + u) ≤ Real.log (a / Real.exp 1) := Real.log_le_log hu1 hle
  rw [Real.log_div hapos.ne' hepos.ne', Real.log_exp] at hlog
  have := (log1p_bounds u h0 h1).1
  linarith

lemma log_upper (b u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1)
    (hbu : b ≤ (1 + u) * ((363916618873 / 133877442384 : ℝ) - 1 / 10 ^ 20)) (hb : 0 < b) :
    Real.log b ≤ 1 + (u - u^2/2 + u^3/3 - u^4/4 + u^5/5 - u^6/6 + u^7/(1-u)) := by
  have he := e_bounds.1
  have hepos := Real.exp_pos 1
  have hu1 : 0 < 1 + u := by linarith
  have hle : b / Real.exp 1 ≤ 1 + u := by
    rw [div_le_iff₀ hepos]
    have := mul_le_mul_of_nonneg_left he hu1.le
    linarith
  have hb' : 0 < b / Real.exp 1 := div_pos hb hepos
  have hlog : Real.log (b / Real.exp 1) ≤ Real.log (1 + u) := Real.log_le_log hb' hle
  rw [Real.log_div hb.ne' hepos.ne', Real.log_exp] at hlog
  have := (log1p_bounds u h0 h1).2
  linarith


lemma log_rho_bounds :
    (0.09748962127725 : ℝ) ≤ Real.log (689 / 625) ∧ Real.log (689 / 625) ≤ 0.09748962127726 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -(64 / 625 : ℝ)) (by norm_num) 16
  have e1 : (1 : ℝ) - -(64 / 625) = 689 / 625 := by norm_num
  rw [e1] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  obtain ⟨hl, hr⟩ := abs_le.mp h
  norm_num at hl hr
  constructor <;> linarith

lemma log_ratio_bounds :
    (1.0083630590463 : ℝ) ≤ Real.log (15109 / 5512) ∧ Real.log (15109 / 5512) ≤ 1.0083630590464 := by
  have hl := log_lower (15109 / 5512) 0.00839812711526161 (by norm_num) (by norm_num) (by norm_num)
  have hu := log_upper (15109 / 5512) 0.00839812711526162 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at hl hu
  constructor <;> linarith

end ChoresWMMS.RPN

open ChoresWMMS.RPN

theorem solution :
    (4.1242345292 : ℝ) < 689 / 625 + (1 + Real.log ((15109 / 5000) / (689 / 625))) /
        ((1 + Real.log (689 / 625)) / (689 / 625) - 1 / (15109 / 5000)) ∧
    689 / 625 + (1 + Real.log ((15109 / 5000) / (689 / 625))) /
        ((1 + Real.log (689 / 625)) / (689 / 625) - 1 / (15109 / 5000)) < 4.1242345294 := by
  have e : (15109 / 5000 : ℝ) / (689 / 625) = 15109 / 5512 := by norm_num
  rw [e]
  obtain ⟨a1, a2⟩ := log_rho_bounds
  obtain ⟨b1, b2⟩ := log_ratio_bounds
  generalize Real.log (689 / 625) = L1 at a1 a2 ⊢
  generalize Real.log (15109 / 5512) = L2 at b1 b2 ⊢
  have hD1 : (1 + 0.09748962127725) / (689 / 625) - 1 / (15109 / 5000) ≤
      (1 + L1) / (689 / 625) - 1 / (15109 / 5000 : ℝ) := by
    have : (1 + 0.09748962127725) / (689 / 625 : ℝ) ≤ (1 + L1) / (689 / 625) :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    linarith
  have hD2 : (1 + L1) / (689 / 625) - 1 / (15109 / 5000 : ℝ) ≤
      (1 + 0.09748962127726) / (689 / 625) - 1 / (15109 / 5000) := by
    have : (1 + L1) / (689 / 625 : ℝ) ≤ (1 + 0.09748962127726) / (689 / 625) :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    linarith
  have hDpos : (0 : ℝ) < (1 + 0.09748962127725) / (689 / 625) - 1 / (15109 / 5000) := by norm_num
  set D := (1 + L1) / (689 / 625) - 1 / (15109 / 5000 : ℝ) with hD
  have hDp : 0 < D := lt_of_lt_of_le hDpos hD1
  constructor
  · have h1 : (1 + 1.0083630590463) / ((1 + 0.09748962127726) / (689 / 625) - 1 / (15109 / 5000))
        ≤ (1 + L2) / D := by
      apply div_le_div₀ (by linarith) (by linarith) hDp hD2
    have h2 : (4.1242345292 : ℝ) < 689 / 625 +
        (1 + 1.0083630590463) / ((1 + 0.09748962127726) / (689 / 625) - 1 / (15109 / 5000)) := by
      norm_num
    linarith
  · have h1 : (1 + L2) / D ≤
        (1 + 1.0083630590464) / ((1 + 0.09748962127725) / (689 / 625) - 1 / (15109 / 5000)) := by
      apply div_le_div₀ (by norm_num) (by linarith) hDpos hD1
    have h2 : 689 / 625 + (1 + 1.0083630590464) /
        ((1 + 0.09748962127725) / (689 / 625) - 1 / (15109 / 5000)) < (4.1242345294 : ℝ) := by
      norm_num
    linarith
