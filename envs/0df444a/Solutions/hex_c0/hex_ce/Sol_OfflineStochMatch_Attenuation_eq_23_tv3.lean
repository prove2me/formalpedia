-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.eq_23_tv3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:46:41.385592+00:00
-- url     : https://prove2.me/submissions/0ad2cf9f-cc65-476c-af87-319f21a20b0b

import Mathlib
import Definitions.hex_20.hex_28.Def_OfflineStochMatch_Attenuation_Setting

namespace OfflineStochMatch.Attenuation.PairAux

open Real

lemma integral_exp_poly7 (c b0 b1 b2 b3 b4 b5 b6 b7 : ℝ) :
    ∫ x in (0 : ℝ)..1, Real.exp (-(c * x)) *
      ((c * b0 - b1) + (c * b1 - 2 * b2) * x + (c * b2 - 3 * b3) * x ^ 2 +
        (c * b3 - 4 * b4) * x ^ 3 + (c * b4 - 5 * b5) * x ^ 4 + (c * b5 - 6 * b6) * x ^ 5 +
        (c * b6 - 7 * b7) * x ^ 6 + c * b7 * x ^ 7)
      = b0 - Real.exp (-c) * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => -Real.exp (-(c * x)) *
        (b0 + b1 * x + b2 * x ^ 2 + b3 * x ^ 3 + b4 * x ^ 4 + b5 * x ^ 5 + b6 * x ^ 6 +
          b7 * x ^ 7))
        (Real.exp (-(c * x)) *
          ((c * b0 - b1) + (c * b1 - 2 * b2) * x + (c * b2 - 3 * b3) * x ^ 2 +
            (c * b3 - 4 * b4) * x ^ 3 + (c * b4 - 5 * b5) * x ^ 4 + (c * b5 - 6 * b6) * x ^ 5 +
            (c * b6 - 7 * b7) * x ^ 6 + c * b7 * x ^ 7)) x := by
    intro x _
    have h1 : HasDerivAt (fun x => Real.exp (-(c * x))) (Real.exp (-(c * x)) * (-c)) x := by
      have := ((hasDerivAt_id x).const_mul c).neg.exp
      simpa using this
    have hp : HasDerivAt
        (fun x => b0 + b1 * x + b2 * x ^ 2 + b3 * x ^ 3 + b4 * x ^ 4 + b5 * x ^ 5 + b6 * x ^ 6 +
          b7 * x ^ 7)
        (b1 + 2 * b2 * x + 3 * b3 * x ^ 2 + 4 * b4 * x ^ 3 + 5 * b5 * x ^ 4 + 6 * b6 * x ^ 5 +
          7 * b7 * x ^ 6) x := by
      have e1 := (hasDerivAt_id x).const_mul b1
      have e2 := (hasDerivAt_pow 2 x).const_mul b2
      have e3 := (hasDerivAt_pow 3 x).const_mul b3
      have e4 := (hasDerivAt_pow 4 x).const_mul b4
      have e5 := (hasDerivAt_pow 5 x).const_mul b5
      have e6 := (hasDerivAt_pow 6 x).const_mul b6
      have e7 := (hasDerivAt_pow 7 x).const_mul b7
      have := (((((((hasDerivAt_const x b0).add e1).add e2).add e3).add e4).add e5).add e6).add e7
      exact this.congr_deriv (by norm_num <;> ring)
    have := h1.neg.mul hp
    exact this.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hint : IntervalIntegrable (fun x => Real.exp (-(c * x)) *
          ((c * b0 - b1) + (c * b1 - 2 * b2) * x + (c * b2 - 3 * b3) * x ^ 2 +
            (c * b3 - 4 * b4) * x ^ 3 + (c * b4 - 5 * b5) * x ^ 4 + (c * b5 - 6 * b6) * x ^ 5 +
            (c * b6 - 7 * b7) * x ^ 6 + c * b7 * x ^ 7))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp
  ring

lemma exp_neg_nat_bounds (n : ℕ) :
    (0.36787944116 : ℝ) ^ n ≤ Real.exp (-(n : ℝ)) ∧ Real.exp (-(n : ℝ)) ≤ (0.3678794412 : ℝ) ^ n := by
  have h : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h]
  have l := Real.exp_neg_one_gt_d9
  have u := Real.exp_neg_one_lt_d9
  exact ⟨pow_le_pow_left₀ (by norm_num) l.le n, pow_le_pow_left₀ (Real.exp_pos _).le u.le n⟩

lemma betaStar_eq : betaStar = 13 / 32 - Real.exp (-4) * (41 / 32) := by
  unfold betaStar
  have := integral_exp_poly7 4 (13 / 32) (5 / 8) (1 / 4) 0 0 0 0 0
  have e : (13 / 32 : ℝ) - Real.exp (-4) * (41 / 32) =
      13 / 32 - Real.exp (-4) * (13 / 32 + 5 / 8 + 1 / 4 + 0 + 0 + 0 + 0 + 0) := by ring
  rw [e, ← this]
  apply intervalIntegral.integral_congr
  intro x _
  simp only
  have : Real.exp (-2 * x) ^ 2 = Real.exp (-(4 * x)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc (Real.exp (-2 * x) + x * Real.exp (-2 * x)) ^ 2
      = Real.exp (-2 * x) ^ 2 * (1 + x) ^ 2 := by ring
    _ = _ := by rw [this]; ring

lemma aT_lower (aT : ℝ → ℝ) (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2)) (w : ℝ) :
    1 - 1 / 2 * w ≤ aT w := by
  rcases haT with h | h <;> subst h
  · unfold expAtt
    have := Real.add_one_le_exp (-(1 / 2 * w)); linarith
  · simp [linAtt]

lemma taylor_le (u : ℝ) (hu : 0 ≤ u) : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
  have := Real.sum_le_exp_of_nonneg hu 4
  simp [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- Pair bound for patiences `(2,3)`. -/
theorem pair_2_3 (aT : ℝ → ℝ) (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2))
    (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    betaStar ≤ aT w * ∫ x in (0 : ℝ)..1,
      (Real.exp (-(x * (2 - w))) + x * Real.exp (-(x * (2 - w)))) *
        (Real.exp (-(x * (3 - w))) * (1 + 2 * x + 2 * x ^ 2)) := by
  obtain ⟨h0, h1⟩ := hw
  -- antiderivative coefficients
  set b0 : ℝ := 2 * (852 * w ^ 3 + 1420 * w ^ 2 + 2215 * w + 3150) / 15625
  set b1 : ℝ := (1704 * w ^ 3 + 2840 * w ^ 2 + 4430 * w + 3175) / 3125
  set b2 : ℝ := 2 * (426 * w ^ 3 + 710 * w ^ 2 + 795 * w + 325) / 625
  set b3 : ℝ := 2 * (142 * w ^ 3 + 195 * w ^ 2 + 140 * w + 25) / 125
  set b4 : ℝ := 4 * w * (47 * w ^ 2 + 45 * w + 15) / 75
  set b5 : ℝ := 4 * w ^ 2 * (32 * w + 15) / 75
  set b6 : ℝ := 8 * w ^ 3 / 15
  have hI := integral_exp_poly7 5 b0 b1 b2 b3 b4 b5 b6 0
  have hlow : b0 - Real.exp (-5) * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + 0) ≤
      ∫ x in (0 : ℝ)..1, (Real.exp (-(x * (2 - w))) + x * Real.exp (-(x * (2 - w)))) *
        (Real.exp (-(x * (3 - w))) * (1 + 2 * x + 2 * x ^ 2)) := by
    rw [← hI]
    apply intervalIntegral.integral_mono_on (by norm_num)
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    intro x hx
    obtain ⟨hx0, _⟩ := hx
    have hsplit : (Real.exp (-(x * (2 - w))) + x * Real.exp (-(x * (2 - w)))) *
        (Real.exp (-(x * (3 - w))) * (1 + 2 * x + 2 * x ^ 2))
        = Real.exp (-(5 * x)) * (Real.exp (2 * x * w) * ((1 + x) * (1 + 2 * x + 2 * x ^ 2))) := by
      have : Real.exp (-(x * (2 - w))) * Real.exp (-(x * (3 - w))) =
          Real.exp (-(5 * x)) * Real.exp (2 * x * w) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc _ = (Real.exp (-(x * (2 - w))) * Real.exp (-(x * (3 - w)))) *
            ((1 + x) * (1 + 2 * x + 2 * x ^ 2)) := by ring
        _ = _ := by rw [this]; ring
    rw [hsplit]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have ht := taylor_le (2 * x * w) (by positivity)
    have hp : 0 ≤ (1 + x) * (1 + 2 * x + 2 * x ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_right ht hp
    simp only [b0, b1, b2, b3, b4, b5, b6]
    nlinarith [this]
  have hInn : 0 ≤ ∫ x in (0 : ℝ)..1, (Real.exp (-(x * (2 - w))) + x * Real.exp (-(x * (2 - w)))) *
        (Real.exp (-(x * (3 - w))) * (1 + 2 * x + 2 * x ^ 2)) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx; obtain ⟨hx0, _⟩ := hx; positivity
  have hc : 0 ≤ 1 - 1 / 2 * w := by linarith
  have h1' := mul_le_mul_of_nonneg_right (aT_lower aT haT w) hInn
  have h2' := mul_le_mul_of_nonneg_left hlow hc
  suffices betaStar ≤ (1 - 1 / 2 * w) * (b0 - Real.exp (-5) * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + 0)) by
    linarith
  rw [betaStar_eq]
  obtain ⟨E4l, _⟩ := exp_neg_nat_bounds 4
  obtain ⟨_, E5u⟩ := exp_neg_nat_bounds 5
  push_cast at E4l E5u
  set E4 := Real.exp (-4)
  set E := Real.exp (-5)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hQ1 : 0 ≤ b0 + b1 + b2 + b3 + b4 + b5 + b6 + 0 := by
    simp only [b0, b1, b2, b3, b4, b5, b6]; positivity
  have step : (1 - 1 / 2 * w) * (b0 - (0.3678794412 : ℝ) ^ 5 * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + 0))
      ≤ (1 - 1 / 2 * w) * (b0 - E * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + 0)) := by
    apply mul_le_mul_of_nonneg_left _ hc
    nlinarith [mul_le_mul_of_nonneg_right E5u hQ1]
  have hb : 13 / 32 - E4 * (41 / 32) ≤ 13 / 32 - (0.36787944116 : ℝ) ^ 4 * (41 / 32) := by
    nlinarith
  refine le_trans hb (le_trans ?_ step)
  simp only [b0, b1, b2, b3, b4, b5, b6]
  have hw2 : w ^ 2 ≤ w := by nlinarith
  have hw3 : w ^ 3 ≤ w ^ 2 := by nlinarith
  have hw4 : w ^ 4 ≤ w ^ 3 := by nlinarith
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), pow_nonneg h0 3, pow_nonneg h0 4, sq_nonneg (w - 1/2)]

/-- Pair bound for patiences `(3,3)`. -/
theorem pair_3_3 (aT : ℝ → ℝ) (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2))
    (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    betaStar ≤ aT w * ∫ x in (0 : ℝ)..1,
      (Real.exp (-(x * (3 - w))) * (1 + 2 * x + 2 * x ^ 2)) ^ 2 := by
  obtain ⟨h0, h1⟩ := hw
  -- antiderivative coefficients
  set b0 : ℝ := (409 * w ^ 3 + 729 * w ^ 2 + 1197 * w + 1755) / 4374
  set b1 : ℝ := (409 * w ^ 3 + 729 * w ^ 2 + 1197 * w + 1026) / 729
  set b2 : ℝ := (409 * w ^ 3 + 729 * w ^ 2 + 954 * w + 540) / 243
  set b3 : ℝ := 2 * (409 * w ^ 3 + 648 * w ^ 2 + 630 * w + 216) / 243
  set b4 : ℝ := 2 * (191 * w ^ 3 + 243 * w ^ 2 + 153 * w + 27) / 81
  set b5 : ℝ := 4 * w * (31 * w ^ 2 + 27 * w + 9) / 27
  set b6 : ℝ := 4 * w ^ 2 * (19 * w + 9) / 27
  set b7 : ℝ := 8 * w ^ 3 / 9
  have hI := integral_exp_poly7 6 b0 b1 b2 b3 b4 b5 b6 b7
  have hlow : b0 - Real.exp (-6) * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) ≤
      ∫ x in (0 : ℝ)..1, (Real.exp (-(x * (3 - w))) * (1 + 2 * x + 2 * x ^ 2)) ^ 2 := by
    rw [← hI]
    apply intervalIntegral.integral_mono_on (by norm_num)
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    intro x hx
    obtain ⟨hx0, _⟩ := hx
    have hsplit : (Real.exp (-(x * (3 - w))) * (1 + 2 * x + 2 * x ^ 2)) ^ 2
        = Real.exp (-(6 * x)) * (Real.exp (2 * x * w) * ((1 + 2 * x + 2 * x ^ 2) ^ 2)) := by
      have : Real.exp (-(x * (3 - w))) * Real.exp (-(x * (3 - w))) =
          Real.exp (-(6 * x)) * Real.exp (2 * x * w) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc _ = (Real.exp (-(x * (3 - w))) * Real.exp (-(x * (3 - w)))) *
            ((1 + 2 * x + 2 * x ^ 2) ^ 2) := by ring
        _ = _ := by rw [this]; ring
    rw [hsplit]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have ht := taylor_le (2 * x * w) (by positivity)
    have hp : 0 ≤ (1 + 2 * x + 2 * x ^ 2) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right ht hp
    simp only [b0, b1, b2, b3, b4, b5, b6, b7]
    nlinarith [this]
  have hInn : 0 ≤ ∫ x in (0 : ℝ)..1, (Real.exp (-(x * (3 - w))) * (1 + 2 * x + 2 * x ^ 2)) ^ 2 := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx; obtain ⟨hx0, _⟩ := hx; positivity
  have hc : 0 ≤ 1 - 1 / 2 * w := by linarith
  have h1' := mul_le_mul_of_nonneg_right (aT_lower aT haT w) hInn
  have h2' := mul_le_mul_of_nonneg_left hlow hc
  suffices betaStar ≤ (1 - 1 / 2 * w) * (b0 - Real.exp (-6) * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7)) by
    linarith
  rw [betaStar_eq]
  obtain ⟨E4l, _⟩ := exp_neg_nat_bounds 4
  obtain ⟨_, E5u⟩ := exp_neg_nat_bounds 6
  push_cast at E4l E5u
  set E4 := Real.exp (-4)
  set E := Real.exp (-6)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hQ1 : 0 ≤ b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 := by
    simp only [b0, b1, b2, b3, b4, b5, b6, b7]; positivity
  have step : (1 - 1 / 2 * w) * (b0 - (0.3678794412 : ℝ) ^ 6 * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7))
      ≤ (1 - 1 / 2 * w) * (b0 - E * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7)) := by
    apply mul_le_mul_of_nonneg_left _ hc
    nlinarith [mul_le_mul_of_nonneg_right E5u hQ1]
  have hb : 13 / 32 - E4 * (41 / 32) ≤ 13 / 32 - (0.36787944116 : ℝ) ^ 4 * (41 / 32) := by
    nlinarith
  refine le_trans hb (le_trans ?_ step)
  simp only [b0, b1, b2, b3, b4, b5, b6, b7]
  have hw2 : w ^ 2 ≤ w := by nlinarith
  have hw3 : w ^ 3 ≤ w ^ 2 := by nlinarith
  have hw4 : w ^ 4 ≤ w ^ 3 := by nlinarith
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), pow_nonneg h0 3, pow_nonneg h0 4, sq_nonneg (w - 1/2)]

end OfflineStochMatch.Attenuation.PairAux

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.PairAux in
theorem solution (aT : ℝ → ℝ) (haT : aT = expAtt (1 / 2) ∨ aT = linAtt (1 / 2))
    (ye : ℝ) (hye : ye ∈ Set.Icc (0 : ℝ) 1) :
    betaStar ≤ aT ye * ∫ x in (0 : ℝ)..1,
      (Real.exp (-(x * (2 - ye))) + x * Real.exp (-(x * (2 - ye)))) *
        (Real.exp (-(x * (3 - ye))) * (1 + 2 * x + 2 * x ^ 2)) :=
  pair_2_3 aT haT ye hye
