-- Prove2me | Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
-- name    : Kyprianou.Ch06.WorkerA.publishedLevyToChapterSixSource
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:19:27.675614+00:00
-- url     : https://prove2.me/theorems/42f081b5-f535-4764-b9fb-6290b3be1e18
-- title:
--   Published genuine Lévy process implies Chapter 6 source interface
-- statement:
--   A measurable-coordinate genuine Lean Lévy process satisfies the equivalent Chapter 6 increment, initial value and càdlàg source conditions.
-- source:
--   Kyprianou (2006), Chapter 6 Exercise 6.1.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.publishedLevyToChapterSixSource {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsLevyProcess X P) (hm : ∀ t, Measurable (X t)) :
    Kyprianou.Ch06.IsRealLevyProcess P X := by
  sorry
