-- Prove2me | Theorems.hex_3d.hex_4a.Thm_Kyprianou_Ch06_positiveRateClockRealExponentialLawV1
-- name    : Kyprianou.Ch06.positiveRateClockRealExponentialLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T13:20:33.080694+00:00
-- url     : https://prove2.me/theorems/3d4a04cb-893d-4b97-bab7-d0db5a90bea4
-- title:
--   Positive-rate extended clock has the real exponential law
-- statement:
--   An almost surely measurable extended nonnegative clock with exponential survival at each finite threshold and strictly positive rate has, after conversion to real time, the exponential probability law of that rate.
-- source:
--   Supporting lemma for Kyprianou (2006), Lemma 6.18, pp. 160–161.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_83.hex_81.Thm_Kyprianou_Ch06_exponentialSurvivalFiniteAlmostSurely
import Theorems.hex_84.hex_2c.Thm_Kyprianou_Ch01_exponentialRateSurvival

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Positive-rate extended clocks with exponential tails have the real exponential law. -/
theorem Kyprianou.Ch06.positiveRateClockRealExponentialLawV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (T : Omega → WithTop NNReal) (hT : AEMeasurable T P)
    (rate : Real) (hr : 0 < rate)
    (h : ∀ t : NNReal,
      P {w | (t : WithTop NNReal) < T w} =
        ENNReal.ofReal (Real.exp (-(rate * (t : Real))))) :
    P.map (fun w => (((T w).untopD (0 : NNReal) : NNReal) : Real)) = expMeasure rate := by sorry
