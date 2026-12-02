-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailMapRestrictZeroFiberEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T22:57:13.036641+00:00
-- url     : https://prove2.me/submissions/0ca2a71f-0911-48f2-85d2-baaad6a3e656

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
import Theorems.hex_73.hex_15.Thm_Kyprianou_Ch06_Bridges_TailShiftMapMeasurableV2__731543
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_b9.hex_cb.Thm_Kyprianou_Ch06_Bridges_tailMapRestrictInterEqV2
import Theorems.hex_bb.hex_c3.Thm_Kyprianou_Ch06_Bridges_tailShiftZeroPreimageDisjointTailV2
import Theorems.hex_26.hex_16.Thm_Kyprianou_Ch06_Bridges_tailShiftPosPreimageDisjointPriorV2
import Theorems.hex_23.hex_13.Thm_Kyprianou_Ch06_Bridges_tailShiftPriorSubsetZeroFiberV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → T ⊆ {b : NNReal × ExcursionMarkV2 | b.1 = 0} → ((((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) T) = 0) := by
  intro hTm hTsub
  have hShift := Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hGen := Kyprianou.Ch06.Bridges.TailShiftMapMeasurableV2 (ExcursionMarkV2) s
  have hUnionTail := Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2 s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hInterTail := Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hMapInter := Kyprianou.Ch06.Bridges.tailMapRestrictInterEqV2
  have hZeroDisj := Kyprianou.Ch06.Bridges.tailShiftZeroPreimageDisjointTailV2
  have hPosDisj := Kyprianou.Ch06.Bridges.tailShiftPosPreimageDisjointPriorV2
  have hZeroFib := Kyprianou.Ch06.Bridges.tailShiftPriorSubsetZeroFiberV2 s
  obtain ⟨hMeasShift, hAddInv, hPosTail, hBounds⟩ := hGen
  obtain ⟨hInterEmpty, hDisj, hUnivEqPf⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable Kyprianou.Ch06.excursionDepthV2 := hProj.2.1
  have hTermMeas : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hProj.2.2
  have hLifeUse : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hLifeMeas
  have hDepthUse : Measurable Kyprianou.Ch06.excursionDepthV2 := hDepthMeas
  have hTermUse : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hTermMeas
  have hMap := hMapInter mu s T hTm
  have hDisjUse := hZeroDisj s T hTsub
  have hShiftUse := hShift
  have hUnionUse := hUnionTail
  rw [hMap, hDisjUse]
  exact measure_empty
