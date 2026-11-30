-- Prove2me | solution 1 for Auto.aux_mainTwisted_rpow_weighted_product
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:46:13.198925+00:00
-- url     : https://prove2.me/submissions/87c728de-27c6-4828-8051-eca1712aeef9

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(C : ℝ) (q : ℕ) :
    ENNReal.ofReal (Real.rpow 2 ((q : ℝ) / 4)) *
      ENNReal.ofReal (C * Real.rpow 2 (-(((q + 1 : ℕ) : ℝ) / 2))) =
      ENNReal.ofReal (C * Real.rpow 2 (-(1 / 2 : ℝ) - ((q : ℝ) / 4))) := by
  show ENNReal.ofReal ((2 : ℝ) ^ ((q : ℝ) / 4)) * ENNReal.ofReal (C * (2 : ℝ) ^ (-(((q + 1 : ℕ) : ℝ) / 2))) =
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 2 : ℝ) - ((q : ℝ) / 4)))
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  congr 1
  rw [mul_left_comm, ← Real.rpow_add (by norm_num)]
  congr 2; push_cast; ring
