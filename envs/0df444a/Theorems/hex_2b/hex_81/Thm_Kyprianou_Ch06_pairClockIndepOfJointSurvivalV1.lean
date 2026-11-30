-- Prove2me | Theorems.hex_2b.hex_81.Thm_Kyprianou_Ch06_pairClockIndepOfJointSurvivalV1
-- name    : Kyprianou.Ch06.pairClockIndepOfJointSurvivalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:13:01.414054+00:00
-- url     : https://prove2.me/theorems/2b810ec8-c137-591b-82ce-e5128adc101d
-- title:
--   Joint survival factorisation implies independence of two extended clocks
-- statement:
--   Two almost surely measurable extended nonnegative clocks are independent if their joint upper-tail probabilities factor at all thresholds.
-- source:
--   Supporting lemma for Kyprianou (2006), Lemma 6.18, pp. 160–161.

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Theorems.hex_ae.hex_61.Thm_Kyprianou_Ch06_competingClockUpperRectangleMeasureExt

open MeasureTheory Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Joint upper-tail factorisation determines independence of the two clocks. -/
theorem Kyprianou.Ch06.pairClockIndepOfJointSurvivalV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f g : Omega → WithTop NNReal)
    (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (h : ∀ s t : WithTop NNReal,
      P {w | s < f w ∧ t < g w} =
        P {w | s < f w} * P {w | t < g w}) :
    IndepFun f g P := by sorry
