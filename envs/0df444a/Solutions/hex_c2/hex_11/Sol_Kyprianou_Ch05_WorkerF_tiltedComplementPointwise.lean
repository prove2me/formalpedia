-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.tiltedComplementPointwise
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:26:11.323566+00:00
-- url     : https://prove2.me/submissions/ac49e0cf-0405-40c1-9292-d6b6c887d145

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- Exponential tilting converts the complement factor into a difference of exponentials. -/
theorem solution
    (a b z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z) :
    ENNReal.ofReal (Real.exp (a*z)) *
      ENNReal.ofReal (1-Real.exp (-(a+b)*z)) =
      ENNReal.ofReal (Real.exp (a*z)-Real.exp (-b*z)) := by
  have hn : 0 ≤ 1-Real.exp (-(a+b)*z) := by
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    nlinarith [add_nonneg ha hb]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [mul_sub, mul_one, ← Real.exp_add]
  congr 2
  ring
