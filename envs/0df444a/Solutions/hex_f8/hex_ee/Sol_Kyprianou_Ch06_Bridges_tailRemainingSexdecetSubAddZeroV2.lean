-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailRemainingSexdecetSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T00:59:27.337159+00:00
-- url     : https://prove2.me/submissions/ba3c6731-6be6-4e05-ad66-7d9bdba1fd0c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_38.hex_44.Thm_Kyprianou_Ch06_Bridges_tailShiftMapMeasurableV2
import Theorems.hex_73.hex_15.Thm_Kyprianou_Ch06_Bridges_TailShiftMapMeasurableV2__731543
import Theorems.hex_d9.hex_d9.Thm_Kyprianou_Ch06_Bridges_tailPriorUnionEqUnivV2
import Theorems.hex_f4.hex_cc.Thm_Kyprianou_Ch06_Bridges_priorTailPartitionDisjointV2
import Theorems.hex_30.hex_8c.Thm_Kyprianou_Ch06_Bridges_tailPriorInterEmptyV2
import Theorems.hex_0b.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftPriorTailUnionCoverV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_45.hex_27.Thm_Kyprianou_Ch06_Bridges_tailShiftPosV2
import Theorems.hex_e3.hex_4c.Thm_Kyprianou_Ch06_Bridges_tailShiftSubRestoreV2
import Theorems.hex_87.hex_f3.Thm_Kyprianou_Ch06_Bridges_tailRemainingSubLeSelfV2
import Theorems.hex_e8.hex_27.Thm_Kyprianou_Ch06_Bridges_tailRemainingSelfLeAddV2
import Theorems.hex_99.hex_88.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeQuindecetSubV2
import Theorems.hex_b1.hex_8f.Thm_Kyprianou_Ch06_Bridges_tailRemainingQuindecetSubAddZeroV2
import Theorems.hex_25.hex_5c.Thm_Kyprianou_Ch06_Bridges_tailRemainingZeroLeQuattuordecetSubV2
import Theorems.hex_77.hex_b8.Thm_Kyprianou_Ch06_Bridges_tailRemainingQuattuordecetSubAddZeroV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h := by
  have hShift := Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2 s
  have hGen := Kyprianou.Ch06.Bridges.TailShiftMapMeasurableV2 (ExcursionMarkV2) s
  have hUnionTail := Kyprianou.Ch06.Bridges.tailPriorUnionEqUnivV2 s
  have hPart := Kyprianou.Ch06.Bridges.priorTailPartitionDisjointV2 s
  have hInterTail := Kyprianou.Ch06.Bridges.tailPriorInterEmptyV2 s
  have hCover := Kyprianou.Ch06.Bridges.shiftPriorTailUnionCoverV2 s
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s s (le_refl s)
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hPosPt := Kyprianou.Ch06.Bridges.tailShiftPosV2
  have hSubRestore := Kyprianou.Ch06.Bridges.tailShiftSubRestoreV2
  have hSubLe := Kyprianou.Ch06.Bridges.tailRemainingSubLeSelfV2
  have hSelfLe := Kyprianou.Ch06.Bridges.tailRemainingSelfLeAddV2
  have hZeroLeQuin := Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuindecetSubV2
  have hQuinAddZero := Kyprianou.Ch06.Bridges.tailRemainingQuindecetSubAddZeroV2
  have hZeroLeQuat := Kyprianou.Ch06.Bridges.tailRemainingZeroLeQuattuordecetSubV2
  have hQuatAddZero := Kyprianou.Ch06.Bridges.tailRemainingQuattuordecetSubAddZeroV2
  obtain ⟨hMeasShift, hAddInv, hPosTail, hBounds⟩ := hGen
  obtain ⟨hInterEmpty, hDisj, hUnivEqPf⟩ := hPart
  obtain ⟨hUnionEq, hMeasPriorCover, hMeasTailCover⟩ := hCover
  obtain ⟨hSubTailMono, hSubPriorMono, hMeasTailLt, hMeasPriorLe⟩ := hMono
  have hLifeMeas : Measurable Kyprianou.Ch06.excursionLifetimeV2 := hProj.1
  have hDepthMeas : Measurable Kyprianou.Ch06.excursionDepthV2 := hProj.2.1
  have hTermMeas : Measurable Kyprianou.Ch06.excursionTerminalHeightV2 := hProj.2.2
  have hNewUse := hZeroLeQuin
  exact add_zero _
