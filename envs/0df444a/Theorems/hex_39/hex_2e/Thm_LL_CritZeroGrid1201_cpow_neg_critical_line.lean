-- Prove2me | Theorems.hex_39.hex_2e.Thm_LL_CritZeroGrid1201_cpow_neg_critical_line
-- name    : LL_CritZeroGrid1201.cpow_neg_critical_line
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-03T01:29:22.69575+00:00
-- url     : https://prove2.me/theorems/392ef87c-5eab-5980-8b80-4abc40916a7a
-- title:
--   Positive real complex powers on the critical line
-- statement:
--   For positive x and real t, express the complex power with exponent minus one half minus it as the unit complex exponential of minus t times log x, scaled by the reciprocal square root of x.
-- source:
--   Numerical certificate for https://prove2.me/theorems/07ca50ce-4024-5d6f-9494-b350a4e89f6f

import Mathlib

theorem LL_CritZeroGrid1201.cpow_neg_critical_line (x t : ℝ) (hx : 0 < x) :
    (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) =
      Complex.exp (((-t * Real.log x : ℝ) : ℂ) * Complex.I) *
        ((Real.sqrt x : ℂ)⁻¹) := by sorry
