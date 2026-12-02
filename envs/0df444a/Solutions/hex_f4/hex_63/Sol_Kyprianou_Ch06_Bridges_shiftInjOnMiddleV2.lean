-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftInjOnMiddleV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T18:40:46.626473+00:00
-- url     : https://prove2.me/submissions/fed46a49-e8aa-4a64-98ad-4c626bc1f86f

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
import Theorems.hex_ab.hex_f6.Thm_Kyprianou_Ch06_Bridges_priorTailSliceCoverV2
import Theorems.hex_13.hex_46.Thm_Kyprianou_Ch06_Bridges_middleSliceDisjointV2
import Theorems.hex_14.hex_12.Thm_Kyprianou_Ch06_Bridges_shiftedSliceBoundV2
import Theorems.hex_5a.hex_d0.Thm_Kyprianou_Ch06_Bridges_shiftMonoOnMiddleV2
import Theorems.hex_fe.hex_43.Thm_Kyprianou_Ch06_Bridges_tailShiftStrictMonoV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    (s t : NNReal) (hle : s ≤ t) :
    (∀ a b : NNReal × ExcursionMarkV2, s < a.1 → a.1 ≤ t →
      s < b.1 → b.1 ≤ t →
      (a.1 - s, a.2) = (b.1 - s, b.2) → a = b) ∧
      (MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2))) := by
  have hCover := Kyprianou.Ch06.Bridges.priorTailSliceCoverV2 s t hle
  have hDisj := Kyprianou.Ch06.Bridges.middleSliceDisjointV2 s t hle
  have hBound := Kyprianou.Ch06.Bridges.shiftedSliceBoundV2 s t hle
  have hMonoMid := Kyprianou.Ch06.Bridges.shiftMonoOnMiddleV2 s t hle
  have hMono := Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2 s t hle
  have hProj := Kyprianou.Ch06.Bridges.canonicalExcursionMarkProjectionsMeasurableV2
  have hStrictAll := Kyprianou.Ch06.Bridges.tailShiftStrictMonoV2
  obtain ⟨hB1, hB2, hMeasMid, hShiftMeas⟩ := hBound
  obtain ⟨hM, _, _⟩ := hMonoMid
  have hInj : ∀ a b : NNReal × ExcursionMarkV2, s < a.1 → a.1 ≤ t →
      s < b.1 → b.1 ≤ t →
      (a.1 - s, a.2) = (b.1 - s, b.2) → a = b := by
    intro a b hsa _ hsb _ heq
    have hpair : (a.1 - s = b.1 - s ∧ a.2 = b.2) := by
      exact (Prod.mk.injEq _ _ _ _).mp heq
    obtain ⟨h1, h2⟩ := hpair
    have hsa' : s ≤ a.1 := le_of_lt hsa
    have hsb' : s ≤ b.1 := le_of_lt hsb
    have hfst : a.1 = b.1 := by
      have e1 : (a.1 - s) + s = a.1 := tsub_add_cancel_of_le hsa'
      have e2 : (b.1 - s) + s = b.1 := tsub_add_cancel_of_le hsb'
      rw [h1] at e1
      rw [e1] at e2
      exact e2
    have hpair2 : (a.1, a.2) = (b.1, b.2) := by
      rw [hfst, h2]
    exact Prod.mk.injEq a.1 a.2 b.1 b.2 ▸ hpair2
  exact ⟨hInj, hMeasMid, hShiftMeas⟩
