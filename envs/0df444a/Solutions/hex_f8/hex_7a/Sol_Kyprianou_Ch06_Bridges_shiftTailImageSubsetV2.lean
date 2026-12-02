-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftTailImageSubsetV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:52:22.261974+00:00
-- url     : https://prove2.me/submissions/6abf4c11-022e-48d5-8319-2e587b46b94e

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_0f.hex_9c.Thm_Kyprianou_Ch06_Bridges_middleUnionTailEqV2
import Theorems.hex_22.hex_d2.Thm_Kyprianou_Ch06_Bridges_shiftTailStrictBoundV2
import Theorems.hex_f4.hex_63.Thm_Kyprianou_Ch06_Bridges_shiftInjOnMiddleV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ''
      {a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {b : NNReal × ExcursionMarkV2 | t - s < b.1}) ∧
      (MeasurableSet {b : NNReal × ExcursionMarkV2 | t - s < b.1} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2)))) := by
  have hMidTail := Kyprianou.Ch06.Bridges.middleUnionTailEqV2 s t hle
  have hTailBound := Kyprianou.Ch06.Bridges.shiftTailStrictBoundV2 s t hle
  have hInj := Kyprianou.Ch06.Bridges.shiftInjOnMiddleV2 s t hle
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  obtain ⟨hEqMT, hMeasU, hMeasSlt⟩ := hMidTail
  have hEqUse := hEqMT
  have hMeasUUse := hMeasU
  have hMeasSltUse := hMeasSlt
  have hInjUse := hInj
  have hProjUse := hProj
  obtain ⟨hB, hMeasTail, hShiftMeas⟩ := hTailBound
  have hBUse := hB
  have hTailUse := hMeasTail
  have hSubMono : ({a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
    obtain ⟨hsub, _, _, _⟩ := hMono
    exact hsub
  have hSub : ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ''
      {a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {b : NNReal × ExcursionMarkV2 | t - s < b.1}) := by
    rintro b ⟨a, hta, rfl⟩
    show t - s < a.1 - s
    obtain ⟨_, hlt, _⟩ := hB a hta
    exact hlt
  have hMeas : MeasurableSet {b : NNReal × ExcursionMarkV2 | t - s < b.1} := by
    exact measurable_fst measurableSet_Ioi
  exact ⟨hSub, hMeas, hShiftMeas⟩
