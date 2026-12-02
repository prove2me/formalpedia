-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T19:41:05.720146+00:00
-- url     : https://prove2.me/submissions/b38940e3-dbc0-4a00-9a63-20eeeb4d7f87

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_21.hex_31.Thm_Kyprianou_Ch06_Bridges_tailPriorAddEqUnivV2
import Theorems.hex_23.hex_84.Thm_Kyprianou_Ch06_Bridges_priorTailCrossRestrictEqZeroV2
import Theorems.hex_1f.hex_8c.Thm_Kyprianou_Ch06_Bridges_priorTailCrossRestrictEqZeroReverseV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_55.hex_1c.Thm_Kyprianou_Ch06_Bridges_priorTailRestrictAddExcursionV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) :
    ({a : NNReal × ExcursionMarkV2 | s < a.1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = Set.univ) := by
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hAddComm := Kyprianou.Ch06.Bridges.tailPriorAddEqUnivV2
  have hCross := Kyprianou.Ch06.Bridges.priorTailCrossRestrictEqZeroV2
  have hCrossRev := Kyprianou.Ch06.Bridges.priorTailCrossRestrictEqZeroReverseV2
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hAddCore := Kyprianou.Ch06.Bridges.priorTailRestrictAddExcursionV2
  obtain ⟨hInterEmpty, hDisj, hUniv⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable excursionDepthV2 := hProj.2.1
  have hTermMeas : Measurable excursionTerminalHeightV2 := hProj.2.2
  have hMeasPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hMeasPriorLe
  have hMeasTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hMeasTailLt
  have hCoverPrior : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hMeasPriorCover
  have hCoverTail : MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1} := hMeasTailCover
  have hSubPriorRefl : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := hSubPriorMono
  have hSubTailRefl : {a : NNReal × ExcursionMarkV2 | s < a.1} ⊆ {a : NNReal × ExcursionMarkV2 | s < a.1} := hSubTailMono
  have hPriorUnion : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := hUniv
  have hPriorUnionCover : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := hUnionEq
  have hInterUse : {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∩ {a : NNReal × ExcursionMarkV2 | s < a.1} = ∅ := hInterEmpty
  have hDisjUse : Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} {a : NNReal × ExcursionMarkV2 | s < a.1} := hDisj
  have hComm : {a : NNReal × ExcursionMarkV2 | s < a.1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} := by
    exact Set.union_comm _ _
  have hLifeUse : Measurable excursionLifetimeV2 := hLifeMeas
  have hDepthUse : Measurable excursionDepthV2 := hDepthMeas
  have hTermUse : Measurable excursionTerminalHeightV2 := hTermMeas
  calc {a : NNReal × ExcursionMarkV2 | s < a.1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} := hComm
    _ = Set.univ := hPriorUnion
