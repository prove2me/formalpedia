-- Prove2me | Theorems.hex_10.hex_81.Thm_Kyprianou_Ch07_aemeasurableTotalOccupationTimeV2
-- name    : Kyprianou.Ch07.aemeasurableTotalOccupationTimeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:44:54.166727+00:00
-- url     : https://prove2.me/theorems/108120c8-d705-5a0c-b724-a3fdc7c128b9
-- title:
--   Total real Lévy occupation time is almost-everywhere measurable
-- statement:
--   A real Lévy process as defined in Chapter 6 has an almost-everywhere measurable total occupation time at every radius. Use a universal measurable time-coordinate evaluator and the common full-measure right-continuity event.
-- source:
--   Kyprianou (2006), Theorem 7.5, printed p. 184: supporting Lean lemma.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false
open Kyprianou.Ch07

theorem Kyprianou.Ch07.aemeasurableTotalOccupationTimeV2
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (a : Real) : AEMeasurable (occupationTime X a) P := by
  sorry
