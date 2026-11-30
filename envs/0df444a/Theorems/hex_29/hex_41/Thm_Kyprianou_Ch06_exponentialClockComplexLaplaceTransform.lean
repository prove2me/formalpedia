-- Prove2me | Theorems.hex_29.hex_41.Thm_Kyprianou_Ch06_exponentialClockComplexLaplaceTransform
-- name    : Kyprianou.Ch06.exponentialClockComplexLaplaceTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:22:28.913255+00:00
-- url     : https://prove2.me/theorems/29410d49-0a2d-58bf-8f57-9584059a02de
-- title:
--   Complex Laplace transform of the exponential clock
-- statement:
--   Use the exponential density, transfer the integral to Lebesgue measure and combine the exponents on nonnegative time. The singleton zero is Lebesgue null. Integrate the complex exponential on the positive half-line using the negative real part of -(p+z). Simplify to p/(p+z).
-- source:
--   Kyprianou (2006), Lemma 6.17

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem exponentialClockComplexLaplaceTransform (p : Real) (hp : 0 < p) (z : Complex) (hz : 0 ≤ z.re) :
    (∫ x : Real, Complex.exp (-z * (x : Complex)) ∂expMeasure p) =
      (p : Complex) / ((p : Complex) + z) := by
  sorry
end Kyprianou.Ch06
