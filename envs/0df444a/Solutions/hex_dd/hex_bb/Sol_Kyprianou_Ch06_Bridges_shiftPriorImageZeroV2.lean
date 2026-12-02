-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftPriorImageZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T19:00:51.457966+00:00
-- url     : https://prove2.me/submissions/e2094f2c-d25d-44ee-8d95-9ec1a6ff9dd2

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_cc.hex_56.Thm_Kyprianou_Ch06_Bridges_shiftPairLifetimeMeasurableV2
import Theorems.hex_08.hex_d2.Thm_Kyprianou_Ch06_Bridges_shiftCollapsePriorV2
import Theorems.hex_7e.hex_a7.Thm_Kyprianou_Ch06_Bridges_shiftInjOnTailV2
import Theorems.hex_f4.hex_63.Thm_Kyprianou_Ch06_Bridges_shiftInjOnMiddleV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ''
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆
      {b : NNReal × ExcursionMarkV2 | b.1 = 0}) ∧
      (MeasurableSet {b : NNReal × ExcursionMarkV2 | b.1 = 0} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2)))) := by
  have hCollapse := Kyprianou.Ch06.Bridges.shiftCollapsePriorV2 s t hle
  have hInjTail := Kyprianou.Ch06.Bridges.shiftInjOnTailV2 s t hle
  have hInjMid := Kyprianou.Ch06.Bridges.shiftInjOnMiddleV2 s t hle
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hShiftPair := Kyprianou.Ch06.Bridges.shiftPairLifetimeMeasurableV2 s
  obtain ⟨hCol, hSubP, hMeasS⟩ := hCollapse
  have hColUse := hCol
  have hSubPUse := hSubP
  have hMeasSUse := hMeasS
  have hSubMono : ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ t}) := by
    obtain ⟨_, hsub, _, _⟩ := hMono
    exact hsub
  have hProjUse := hProj
  have hInjTailUse := hInjTail
  have hShiftMeas : Measurable (fun c : NNReal × ExcursionMarkV2 =>
      (c.1 - s, c.2)) := by
    obtain ⟨hm, _⟩ := hShiftPair
    exact hm
  have hSub : ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ''
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆
      {b : NNReal × ExcursionMarkV2 | b.1 = 0}) := by
    rintro b ⟨a, ha, rfl⟩
    show a.1 - s = 0
    exact hCol a ha
  have hMeas : MeasurableSet {b : NNReal × ExcursionMarkV2 | b.1 = 0} := by
    exact measurable_fst (measurableSet_singleton 0)
  exact ⟨hSub, hMeas, hShiftMeas⟩
