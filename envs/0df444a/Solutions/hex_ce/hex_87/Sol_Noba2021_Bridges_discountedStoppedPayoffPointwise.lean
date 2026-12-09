-- Prove2me | solution 1 for Noba2021.Bridges.discountedStoppedPayoffPointwise
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:34:03.703951+00:00
-- url     : https://prove2.me/submissions/21d6e644-ad81-4782-886c-9821d1a07eea

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (q s t x a b : ℝ) (hq : 0 ≤ q) (hs : 0 ≤ s) (hst : s ≤ t) :
    |Real.exp (-q*t)*w (x+b)-Real.exp (-q*s)*w (x+a)| ≤
      (L:ℝ)*|b-a|+q*t*|w (x+a)| := by
  have ht : 0 ≤ t := hs.trans hst
  have he (u : ℝ) (hu : 0 ≤ u) : Real.exp (-q*u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hq hu])
  have hd : 0 ≤ Real.exp (-q*s)-Real.exp (-q*t) := by
    apply sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hst)]
  have heΔ : Real.exp (-q*s)-Real.exp (-q*t) ≤ q*t := by
    have H := Real.add_one_le_exp (-q*t)
    linarith [he s hs]
  have hL : |w (x+b)-w (x+a)| ≤ (L:ℝ)*|b-a| := by
    have H := hw.norm_sub_le (x+b) (x+a)
    simpa only [Real.norm_eq_abs, show x+b-(x+a)=b-a by ring] using H
  let A := Real.exp (-q*t)*(w (x+b)-w (x+a))
  let B := (Real.exp (-q*t)-Real.exp (-q*s))*w (x+a)
  have hA : |A|≤(L:ℝ)*|b-a| := by
    unfold A
    rw [abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (abs_nonneg _) (he t ht)).trans hL
  have hB : |B|≤q*t*|w (x+a)| := by
    unfold B
    have hh : Real.exp (-q*t)-Real.exp (-q*s) ≤ 0 := by linarith
    rw [abs_mul,abs_of_nonpos hh]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith
  rw [show Real.exp (-q*t)*w (x+b)-Real.exp (-q*s)*w (x+a)=A+B by unfold A B; ring]
  exact (abs_add_le ..).trans (add_le_add hA hB)
