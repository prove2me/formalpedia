-- Prove2me | Theorems.hex_3f.hex_05.Thm_Kyprianou_Ch06_exponentialClockRealMeasureLaw
-- name    : Kyprianou.Ch06.exponentialClockRealMeasureLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:18:11.992614+00:00
-- url     : https://prove2.me/theorems/3f05618e-3250-53f9-9997-c1db1335b144
-- title:
--   Real law of exponential observation clock
-- statement:
--   An independent exponential clock with the stated survival function has exactly Mathlib's expMeasure law on real time. On nonnegative x, the lower-tail event is the complement of the survival event, so its mass is one minus the stated exponential; at negative x it is empty. Equality of the two CDFs identifies the probability measures.
-- source:
--   Kyprianou (2006), Lemma 6.17

import Mathlib.Probability.Distributions.Exponential
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem exponentialClockRealMeasureLaw {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (e : Omega → NNReal) (he : Measurable e)
    (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real)))) :
    Measure.map (fun w => (e w : Real)) P = expMeasure p := by
  sorry
end Kyprianou.Ch06
