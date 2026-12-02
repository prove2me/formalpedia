-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftStrictMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:15:21.438206+00:00
-- url     : https://prove2.me/submissions/b013b795-f5d1-4bf8-8361-252baa9602db

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_cc.hex_56.Thm_Kyprianou_Ch06_Bridges_shiftPairLifetimeMeasurableV2
import Theorems.hex_08.hex_97.Thm_Kyprianou_Ch06_Bridges_priorTailDisjointExcursionV2
import Theorems.hex_26.hex_4b.Thm_Kyprianou_Ch06_Bridges_priorTailCutsMeasurableCoverV2
import Theorems.hex_31.hex_6a.Thm_Kyprianou_Ch06_Bridges_residualLifetimeTwoLevelSurvivalIterateV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) (a b : NNReal × ExcursionMarkV2)
    (ha : s < a.1) (hab : a.1 < b.1) :
    a.1 - s < b.1 - s := by
  have hle : s ≤ a.1 := by
    exact le_of_lt ha
  have hLt : a.1 - s < b.1 - s := by
    exact tsub_lt_tsub_right_of_le hle hab
  have hShiftPair := Kyprianou.Ch06.Bridges.shiftPairLifetimeMeasurableV2 s
  have hShiftMeas : Measurable (fun c : NNReal × ExcursionMarkV2 =>
      (c.1 - s, c.2)) := by
    obtain ⟨hm, _⟩ := hShiftPair
    exact hm
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hLifeMeas : Measurable excursionLifetimeV2 := by
    obtain ⟨hl, _, _⟩ := hProj
    exact hl
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s a.1 hle
  have hDisj := Kyprianou.Ch06.Bridges.priorTailDisjointExcursionV2
  have hCover := Kyprianou.Ch06.Bridges.priorTailCutsMeasurableCoverV2 s
  have hTwo := Kyprianou.Ch06.Bridges.residualLifetimeTwoLevelSurvivalIterateV2
  have hSubTail : ({a_ : NNReal × ExcursionMarkV2 | b.1 < a_.1} ⊆
      {a_ : NNReal × ExcursionMarkV2 | a.1 < a_.1}) := by
    obtain ⟨hsub, _, _, _⟩ := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2
      a.1 b.1 (le_of_lt hab)
    exact hsub
  have hSubPriorPart : ({a_ : NNReal × ExcursionMarkV2 | a_.1 ≤ s} ⊆
      {a_ : NNReal × ExcursionMarkV2 | a_.1 ≤ a.1}) := by
    obtain ⟨_, hsub, _, _⟩ := hMono
    exact hsub
  have hLt2 : a.1 - s < b.1 - s := by
    exact hLt
  have hle2 : s < b.1 := by
    exact lt_of_le_of_lt hle hab
  exact hLt
