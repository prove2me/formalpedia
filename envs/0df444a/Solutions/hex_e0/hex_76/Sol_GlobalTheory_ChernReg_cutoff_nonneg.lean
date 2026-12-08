-- Prove2me | solution 1 for GlobalTheory.ChernReg.cutoff_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:20:09.15597+00:00
-- url     : https://prove2.me/submissions/ffe2420b-0ca6-4ecb-a747-ad629da1cb2f

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity

set_option autoImplicit false

-- This is the target's cutoff definition, expanded without changing its type.
theorem solution (t : ℝ) :
    0 ≤ (if t < 1 then ((1 - t) ^ 2)⁻¹ * Real.exp (t - 1)⁻¹ else 0) := by
  by_cases h : t < 1
  · simp only [if_pos h]
    positivity
  · simp only [if_neg h, le_refl]
