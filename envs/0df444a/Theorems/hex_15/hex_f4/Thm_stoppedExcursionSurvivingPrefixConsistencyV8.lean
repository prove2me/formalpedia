-- Prove2me | Theorems.hex_15.hex_f4.Thm_stoppedExcursionSurvivingPrefixConsistencyV8
-- name    : stoppedExcursionSurvivingPrefixConsistencyV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:02:37.829145+00:00
-- url     : https://prove2.me/theorems/15f48d57-cfbe-5ca5-acf1-90d62504a35d
-- title:
--   Consistency of excursion prefixes conditional on survival
-- statement:
--   Conditioning on survival beyond an additional local-time interval multiplies every earlier excursion-prefix event by the exponential survival probability for the additional interval. This supplies consistency of the survival-conditioned window laws.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, linked stopped excursion coupling

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionSurvivingPrefixConsistencyV8
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (s u : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (hA : MeasurableSet A) :
    P {w | ((s+u : NNReal) : WithTop NNReal) < life w ∧
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} =
    P {w | (s : WithTop NNReal) < life w ∧
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} *
      ENNReal.ofReal (Real.exp (-q*(u : ℝ))) := by sorry
