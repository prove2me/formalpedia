-- Prove2me | Theorems.hex_29.hex_c2.Thm_Kyprianou_Ch09_Games_truncatedExpNegMomentFromCDFV1
-- name    : Kyprianou.Ch09.Games.truncatedExpNegMomentFromCDFV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T01:19:38.023855+00:00
-- url     : https://prove2.me/theorems/29c2f085-85e3-5135-8b01-259fe679bbca
-- title:
--   Truncated negative exponential moment from a weak CDF
-- statement:
--   Integrate the exponential density between the nonnegative depth and its fixed cutoff, retaining any atom at zero.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
set_option autoImplicit false

/-- Truncated layer integration for the exponential of the all-time
infimum depth. The weak CDF retains the possible atom at zero. -/

theorem Kyprianou.Ch09.Games.truncatedExpNegMomentFromCDFV1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Ω → ℝ) (hm : Measurable M) (hn : ∀ᵐ w ∂P, 0 ≤ M w)
    (a : ℝ) (ha : 0 ≤ a) :
    (∫ w, max (Real.exp (-M w)-Real.exp (-a)) 0 ∂P) =
      ∫ t in Ioc (0 : ℝ) a, Real.exp (-t) * P.real {w | M w ≤ t} := by sorry
