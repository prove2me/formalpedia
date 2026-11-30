-- Prove2me | solution 2 for SoberonConvexBody.EllipsoidScalar.fourth_power_expansion
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:40:38.154881+00:00
-- url     : https://prove2.me/submissions/f0928c56-b236-494a-9b36-e2d8f42ec78d

import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Mathlib
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar
set_option maxHeartbeats 1000000 in
theorem _root_.solution (a b c d : Real) (hd : 0 ≤ d) (hsmall : d ≤ 1/100)
    (ha : |a-1| ≤ d) (hb : |b| ≤ d) (hc0 : 0 ≤ c) (hc : c ≤ d^2) :
    |positiveRoot a b c ^ 4 - (3-2*a-4*b)| ≤ 200*d^2  := by
  unfold SoberonConvexBody.EllipsoidScalar.positiveRoot
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hapos : 0 < a := by linarith
  have hd2 : d^2 ≤ d/100 := by nlinarith
  have hc1 : c < 1 := by nlinarith
  have hD : 0 ≤ b^2 + a*(1-c) := by
    have : 0 ≤ a * (1-c) := mul_nonneg hapos.le (by linarith)
    positivity
  obtain ⟨r, hr⟩ : ∃ r, r = (Real.sqrt (b^2 + a*(1-c)) - b) / a := ⟨_, rfl⟩
  rw [← hr]
  have hrpos : 0 < r := by
    rw [hr]
    apply div_pos _ hapos
    have h2 : |b| < Real.sqrt (b^2 + a*(1-c)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hapos (sub_pos.2 hc1)])
    linarith [le_abs_self b]
  have heq : a*r^2 + 2*b*r + c - 1 = 0 := by
    have h1 : a * r + b = Real.sqrt (b^2 + a*(1-c)) := by
      rw [hr, mul_div_cancel₀ _ hapos.ne']; ring
    have h2 : (a*r+b)^2 = b^2 + a*(1-c) := by rw [h1, Real.sq_sqrt hD]
    have : a * (a*r^2 + 2*b*r + c - 1) = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_left hapos.ne'
  have up : r ≤ 1 + 2*d := by
    by_contra hlt
    push Not at hlt
    have f1 : 0 ≤ a*(1+2*d)^2 + 2*b*(1+2*d) + c - 1 := by
      have q1 : (1-d)*(1+2*d)^2 ≤ a*(1+2*d)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have q2 : (-d)*(1+2*d) ≤ b*(1+2*d) := mul_le_mul_of_nonneg_right b1 (by linarith)
      nlinarith [q1, q2, hd, hsmall, mul_nonneg hd hd]
    have f2 : 0 < (r - (1+2*d)) * (a*(r+(1+2*d)) + 2*b) := by
      apply mul_pos (by linarith)
      have : (99/100) * 2 ≤ a*(r+(1+2*d)) := by
        apply mul_le_mul (by linarith) (by linarith) (by norm_num) hapos.le
      linarith
    nlinarith [f1, f2, heq]
  have lo : 1 - 2*d ≤ r := by
    by_contra hlt
    push Not at hlt
    have f1 : a*(1-2*d)^2 + 2*b*(1-2*d) + c - 1 ≤ 0 := by
      have q1 : a*(1-2*d)^2 ≤ (1+d)*(1-2*d)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have q2 : b*(1-2*d) ≤ d*(1-2*d) := mul_le_mul_of_nonneg_right b2 (by linarith)
      nlinarith [q1, q2, hd, hsmall, mul_nonneg hd hd, mul_nonneg (mul_nonneg hd hd) (by linarith : (0:ℝ) ≤ 1/100 - d)]
    have f2 : 0 < ((1-2*d) - r) * (a*((1-2*d)+r) + 2*b) := by
      apply mul_pos (by linarith)
      have : (99/100) * (98/100) ≤ a*((1-2*d)+r) := by
        apply mul_le_mul (by linarith) (by linarith) (by norm_num) hapos.le
      linarith
    nlinarith [f1, f2, heq]
  have hs : a * r^2 = 1 - c - 2*b*r := by linarith
  have key : a^2 * (r^4 - (3-2*a-4*b)) = c^2 + 4*b^2*r^2 - 2*c - 4*b*(r-1) + 4*b*c*r
      + 3*(a-1)^2 + 8*(a-1)*b + 2*(a-1)^3 + 4*(a-1)^2*b := by
    have : a^2 * r^4 = (1 - c - 2*b*r)^2 := by rw [← hs]; ring
    linear_combination this
  have ar : |r - 1| ≤ 2*d := abs_le.2 ⟨by linarith, by linarith⟩
  have ac : |c| ≤ d^2 := by rw [abs_of_nonneg hc0]; exact hc
  have rr : |r| ≤ 102/100 := by rw [abs_of_pos hrpos]; linarith
  have aa : |a-1| ≤ d := ha
  have T : ∀ x y X Y : ℝ, |x| ≤ X → |y| ≤ Y → |x*y| ≤ X*Y := by
    intro x y X Y h1 h2; rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have dd : 0 ≤ d^2 := sq_nonneg d
  have t1 : |c^2| ≤ d^2 := by
    rw [abs_of_nonneg (sq_nonneg c)]
    have : c^2 ≤ (d^2)^2 := pow_le_pow_left₀ hc0 hc 2
    nlinarith
  have t2 : |b^2*r^2| ≤ d^2 * (102/100)^2 := by
    refine T _ _ _ _ ?_ ?_
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) rr 2
  have t4 : |b*(r-1)| ≤ d*(2*d) := T _ _ _ _ hb ar
  have t5 : |b*c*r| ≤ d*(d^2)*(102/100) := T _ _ _ _ (T _ _ _ _ hb ac) rr
  have t6 : |(a-1)^2| ≤ d^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) aa 2
  have t7 : |(a-1)*b| ≤ d*d := T _ _ _ _ aa hb
  have t8 : |(a-1)^3| ≤ d^3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) aa 3
  have t9 : |(a-1)^2*b| ≤ d^2*d := T _ _ _ _ t6 hb
  have d3 : d^3 ≤ d^2/100 := by nlinarith [mul_nonneg dd (by linarith : (0:ℝ) ≤ 1/100 - d)]
  have bound : |a^2 * (r^4 - (3-2*a-4*b))| ≤ 40*d^2 := by
    rw [key, abs_le]
    obtain ⟨x1,y1⟩ := abs_le.1 t1
    obtain ⟨x2,y2⟩ := abs_le.1 t2
    obtain ⟨x3,y3⟩ := abs_le.1 ac
    obtain ⟨x4,y4⟩ := abs_le.1 t4
    obtain ⟨x5,y5⟩ := abs_le.1 t5
    obtain ⟨x6,y6⟩ := abs_le.1 t6
    obtain ⟨x7,y7⟩ := abs_le.1 t7
    obtain ⟨x8,y8⟩ := abs_le.1 t8
    obtain ⟨x9,y9⟩ := abs_le.1 t9
    constructor <;> nlinarith [d3, dd]
  have ha2 : (98/100 : ℝ) ≤ a^2 := by nlinarith
  rw [abs_mul, abs_of_nonneg (sq_nonneg a)] at bound
  nlinarith [mul_le_mul_of_nonneg_right ha2 (abs_nonneg (r^4 - (3-2*a-4*b))), abs_nonneg (r^4 - (3-2*a-4*b)), dd]

