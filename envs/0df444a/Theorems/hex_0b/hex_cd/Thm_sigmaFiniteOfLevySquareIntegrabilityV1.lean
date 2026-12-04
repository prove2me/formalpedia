-- Prove2me | Theorems.hex_0b.hex_cd.Thm_sigmaFiniteOfLevySquareIntegrabilityV1
-- name    : sigmaFiniteOfLevySquareIntegrabilityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:39:33.516597+00:00
-- url     : https://prove2.me/theorems/0bcd101f-af44-5ddc-9273-256725962270
-- title:
--   Truncated quadratic integrability gives σ-finite jump intensity
-- statement:
--   A real jump measure with no atom at zero and a finite integral of min(1,z²) is σ-finite. Outside zero the countable threshold sets of z² cover the space and have finite measure by the truncated quadratic bound.
-- source:
--   Lévy jump-measure prerequisite, used in Kyprianou (2006) Theorem 7.7 and Exercise 7.4(iv).

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem sigmaFiniteOfLevySquareIntegrabilityV1
    (ν : Measure ℝ) (hZero : ν {0} = 0)
    (hInt : (∫⁻ z : ℝ, ENNReal.ofReal (min (1 : ℝ) (z ^ 2)) ∂ν) < ⊤) : SigmaFinite ν := by sorry
