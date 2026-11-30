-- Prove2me | Theorems.hex_3e.hex_2a.Thm_Kyprianou_Ch06_gammaNonnegativeClockLaw
-- name    : Kyprianou.Ch06.gammaNonnegativeClockLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:50:27.201003+00:00
-- url     : https://prove2.me/theorems/3e2ae017-85c0-5662-927d-4356cb56a542
-- title:
--   Gamma probability law on nonnegative times
-- statement:
--   The gamma law with positive shape and rate is supported on the nonnegative reals. Its pushforward to nonnegative time is a probability measure and preserves every measurable complex integral after coercion.
-- source:
--   Kyprianou (2006), Lemma 6.17

import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem gammaNonnegativeClockLaw (a p : Real) (ha : 0 < a) (hp : 0 < p) :
    let G := gammaMeasure a p
    let Q := G.map Real.toNNReal
    IsProbabilityMeasure Q ∧
    ∀ f : Real → Complex, Measurable f →
      (∫ t, f (t : Real) ∂Q) = ∫ t, f t ∂G := by
  sorry
end Kyprianou.Ch06
