-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.sliceCoverRestrictUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:31:55.539866+00:00
-- url     : https://prove2.me/submissions/2b3f1032-5672-43cf-89a9-4d314c57d927

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_ab.hex_f6.Thm_Kyprianou_Ch06_Bridges_priorTailSliceCoverV2
import Theorems.hex_13.hex_46.Thm_Kyprianou_Ch06_Bridges_middleSliceDisjointV2
import Theorems.hex_14.hex_12.Thm_Kyprianou_Ch06_Bridges_shiftedSliceBoundV2
import Theorems.hex_57.hex_9e.Thm_Kyprianou_Ch06_Bridges_sliceRestrictVanishV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t)
    (mu : Measure (NNReal × ExcursionMarkV2)) :
    (MeasurableSet ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
      {a : NNReal × ExcursionMarkV2 | t < a.1}) ∧
      (mu.restrict ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
        {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
        {a : NNReal × ExcursionMarkV2 | t < a.1}) = mu) ∧
      (mu.restrict Set.univ = mu)) := by
  have hCover := Kyprianou.Ch06.Bridges.priorTailSliceCoverV2 s t hle
  have hDisj := Kyprianou.Ch06.Bridges.middleSliceDisjointV2 s t hle
  have hBound := Kyprianou.Ch06.Bridges.shiftedSliceBoundV2 s t hle
  have hVanish := Kyprianou.Ch06.Bridges.sliceRestrictVanishV2 s t hle mu
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  obtain ⟨hMeasS, hMeasMid, hMeasT, hUnion, hOuterEmpty⟩ := hCover
  obtain ⟨hD1, hD2, hD3⟩ := hDisj
  have hVanish1 := hVanish.1
  have hMonoSub : ({a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    obtain ⟨hsub, _, _, _⟩ := hMono
    exact hsub
  obtain ⟨hB1, hB2, _, hShiftMeas⟩ := hBound
  have hMeasUnion : MeasurableSet ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
      {a : NNReal × ExcursionMarkV2 | t < a.1}) := by
    exact (hMeasS.union hMeasMid).union hMeasT
  have hRestrictEq : (mu.restrict ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪
      {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∪
      {a : NNReal × ExcursionMarkV2 | t < a.1}) = mu) := by
    rw [hUnion, Measure.restrict_univ]
  have hUnivEq : (mu.restrict (Set.univ : Set (NNReal × ExcursionMarkV2)) = mu) := by
    exact Measure.restrict_univ
  exact ⟨hMeasUnion, hRestrictEq, hUnivEq⟩
