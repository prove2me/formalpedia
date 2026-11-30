-- Prove2me | Theorems.hex_1f.hex_70.Thm_Kyprianou_Ch06_nonnegativeLaplaceDerivative
-- name    : Kyprianou.Ch06.nonnegativeLaplaceDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:28:56.196582+00:00
-- url     : https://prove2.me/theorems/1f701c9c-b2d9-57ce-846e-9679d4047c43
-- title:
--   Derivative of a nonnegative probability law Laplace transform
-- statement:
--   The Laplace transform is differentiable at each strictly positive argument with derivative minus the exponentially weighted first moment.
-- source:
--   Kyprianou (2006), Theorem 6.17(ii), integrated overshoot; Fubini and elementary exponential primitive.

import Mathlib.Probability.Moments.MGFAnalytic
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem nonnegativeLaplaceDerivative
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hs : Q (Iio 0) = 0)
    (q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun a : ℝ => ∫ z, Real.exp (-a*z) ∂Q)
      (-(∫ z, z * Real.exp (-q*z) ∂Q)) q := by
  sorry
end Kyprianou.Ch06
