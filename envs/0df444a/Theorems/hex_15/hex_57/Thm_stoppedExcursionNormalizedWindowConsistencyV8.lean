-- Prove2me | Theorems.hex_15.hex_57.Thm_stoppedExcursionNormalizedWindowConsistencyV8
-- name    : stoppedExcursionNormalizedWindowConsistencyV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:04:55.350752+00:00
-- url     : https://prove2.me/theorems/155748b6-39db-534e-b976-06de0c3d0697
-- title:
--   Survival-conditioned window laws are consistent
-- statement:
--   The law of the prefix up to s is unchanged when one conditions on survival to s plus u instead of s.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, linked stopped excursion coupling

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionNormalizedWindowConsistencyV8
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (s u : NNReal) :
    let pre (w : Ω) := (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let alive (r : NNReal) : Set Ω := {w | (r : WithTop NNReal) < life w}
    (P (alive (s+u)))⁻¹ • Measure.map pre (P.restrict (alive (s+u))) =
      (P (alive s))⁻¹ • Measure.map pre (P.restrict (alive s)) := by sorry
