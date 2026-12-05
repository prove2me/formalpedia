-- Prove2me | Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
-- name    : Kyprianou.Ch08.StageB.strictPassageStoppingTimeWithPastNullSetsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:37:13.130569+00:00
-- url     : https://prove2.me/theorems/2396731b-f24d-57cb-afa4-4b40af646688
-- title:
--   Strict passage is a stopping time under a completed right-continuous filtration
-- statement:
--   For a process with almost surely right-continuous paths, measurable past evaluations, and a right-continuous filtration containing every null event, strict first upper passage is a stopping time.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.strictPassageStoppingTimeWithPastNullSetsV1 {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 m) [F.IsRightContinuous]
    (X : ℝ≥0 → Ω → ℝ) (a : ℝ)
    (hPast : ∀ s t, s ≤ t → Measurable[F t] (X s))
    (hNull : ∀ t A, P A = 0 → MeasurableSet[F t] A)
    (hRight : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    MeasureTheory.IsStoppingTime F (tauPlus X a) := by sorry
