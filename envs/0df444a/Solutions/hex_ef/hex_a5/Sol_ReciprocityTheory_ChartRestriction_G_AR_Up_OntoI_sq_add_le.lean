-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OntoI.sq_add_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T11:55:15.398166+00:00
-- url     : https://prove2.me/submissions/c9a060b8-2ad1-4923-8885-0e9c83572e79

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Norm

open Complex
open Set

set_option autoImplicit false

theorem solution (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  calc
    ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (a + b)) (norm_add_le a b) 2
    _ ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
