-- Prove2me | Theorems.hex_1c.hex_06.Thm_stoppedExcursionShiftedSubwindowLawV9
-- name    : stoppedExcursionShiftedSubwindowLawV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:38:04.040006+00:00
-- url     : https://prove2.me/theorems/1c063815-147a-5ae9-8c72-3d290ffe95c5
-- title:
--   A shifted subwindow has the normalized law of an initial window of equal length
-- statement:
--   Conditional on survival through a horizon, the law of the shifted configuration in any subwindow is the normalized initial-window law of its length.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_9c.hex_ce.Thm_stoppedExcursionNormalizedAdjacentProductLawV9
import Theorems.hex_15.hex_57.Thm_stoppedExcursionNormalizedWindowConsistencyV8
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionShiftedSubwindowLawV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config) (s u H : NNReal) (hH : s+u ≤ H) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    let pre (t : NNReal) (w : Ω) := (config w).restrict {a : E | a.1 ≤ t}
    let next (w : Ω) := (((config w).restrict {a : E | s < a.1}).map
        (fun a => (a.1-s,a.2))).restrict {a : E | a.1 ≤ u}
    Measure.map next (Q H) = Measure.map (pre u) (Q u) := by sorry
