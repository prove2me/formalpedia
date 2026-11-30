-- Prove2me | Theorems.hex_3a.hex_89.Thm_Kyprianou_Ch06_WorkerC_jointKilledCylinderMeasureExt
-- name    : Kyprianou.Ch06.WorkerC.jointKilledCylinderMeasureExt
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:45:06.474259+00:00
-- url     : https://prove2.me/theorems/3a891729-58b0-5416-a0db-9f9be7295023
-- title:
--   Joint lifetime and coordinate cylinder measure uniqueness
-- statement:
--   Two finite joint measures of a lifetime and a coordinate path agree if they agree on every measurable lifetime rectangle and finite coordinate cylinder.
-- source:
--   Kyprianou Chapter 6 Worker C: corrected killed ladder law

import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set MeasurableSpace ProbabilityTheory
set_option autoImplicit false

/-- Finite joint coordinate cylinders with a lifetime rectangle determine the entire law. -/

theorem Kyprianou.Ch06.WorkerC.jointKilledCylinderMeasureExt {I E V : Type} [MeasurableSpace E] [MeasurableSpace V]
    (mu nu : Measure (V × (I → E))) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (h : ∀ (k : Nat) (times : Fin k → I) (A : Fin k → Set E)
      (B : Set V), (∀ j, MeasurableSet (A j)) → MeasurableSet B →
      mu (B ×ˢ {z | ∀ j, z (times j) ∈ A j}) =
        nu (B ×ˢ {z | ∀ j, z (times j) ∈ A j})) :
    mu = nu := by
  sorry
