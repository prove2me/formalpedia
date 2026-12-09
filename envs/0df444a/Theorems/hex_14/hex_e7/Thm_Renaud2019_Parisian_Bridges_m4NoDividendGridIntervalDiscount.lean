-- Prove2me | Theorems.hex_14.hex_e7.Thm_Renaud2019_Parisian_Bridges_m4NoDividendGridIntervalDiscount
-- name    : Renaud2019.Parisian.Bridges.m4NoDividendGridIntervalDiscount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:10:11.531247+00:00
-- url     : https://prove2.me/theorems/14e7ea96-e12e-5a78-9754-7fe0c6e5b754
-- title:
--   No dividend grid interval discount
-- statement:
--   On a cash-free grid interval, the realized discount is the prior discount times the kernel evaluated at the post-payment reserve. The left-continuous reserve at the initial node need not equal that post-payment reserve: zero elapsed time does not affect occupation.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_ed.hex_89.Thm_Renaud2019_Parisian_Bridges_shiftedNegativeOccupation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- On a cash-free grid interval, the realized discount is the prior
discount times the kernel evaluated at the post-payment reserve. The
left-continuous reserve at the initial node need not equal that
post-payment reserve: zero elapsed time does not affect occupation. -/

theorem Renaud2019.Parisian.Bridges.m4NoDividendGridIntervalDiscount (f X : ℝ≥0 → ℝ) (hf : Measurable f) (s h : ℝ≥0)
    (z p q : ℝ)
    (hLocal : ∀ t, 0 < t → t ≤ h → f (s+t) = z+X t) :
    ENNReal.ofReal (Real.exp (-q*(s+h:ℝ≥0)-p*(negativeOccupation (fun t (_ : Unit) => f t) (s+h) ()).toReal)) =
      ENNReal.ofReal (Real.exp (-q*s-p*(negativeOccupation (fun t (_ : Unit) => f t) s ()).toReal)) *
      ENNReal.ofReal (Real.exp (-q*h-p*(negativeOccupation (fun t (_ : Unit) => z+X t) h ()).toReal)) := by sorry
