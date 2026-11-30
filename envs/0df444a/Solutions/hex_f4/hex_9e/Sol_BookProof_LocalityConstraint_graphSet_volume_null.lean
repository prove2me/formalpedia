-- Prove2me | solution 1 for BookProof.LocalityConstraint.graphSet_volume_null
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T15:39:44.141858+00:00
-- url     : https://prove2.me/submissions/c768d9f9-e5c9-4933-9d58-5bab1f7a37bc

-- Generated from ChapterLocalityConstraintNull.lean — solution of BookProof.LocalityConstraint.graphSet_volume_null
import Mathlib
import Definitions.hex_5b.hex_9a.Def_ChapterLocalityConstraintNull
import Theorems.hex_93.hex_bd.Thm_BookProof_LocalityConstraint_graphSet_null
open BookProof.LocalityConstraint




open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {α : Type*} [MeasurableSpace α]

variable {α : Type*} [MeasurableSpace α]

set_option maxHeartbeats 1000000 in
theorem solution {f : ℝ → ℝ} (hf : Measurable f) :
    (volume : Measure (ℝ × ℝ)) (graphSet f) = 0 := by

  rw [Measure.volume_eq_prod]
  exact graphSet_null _ _ hf
