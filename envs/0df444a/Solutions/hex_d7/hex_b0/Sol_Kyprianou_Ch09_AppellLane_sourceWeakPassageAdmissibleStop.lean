-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.sourceWeakPassageAdmissibleStop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:22:04.618293+00:00
-- url     : https://prove2.me/submissions/a90aa4dd-c4c0-46d4-82a7-c9888a7cd390

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_21.hex_22.Thm_Kyprianou_Ch03_entranceHit_firstEntranceIsStoppingTime
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (a : ℝ) : Kyprianou.Ch09.B1.AdmissibleStop F
      (Kyprianou.Ch09.B1.firstWeakAbove X a) := by
  have hLev := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
    P X hX.1
  have hfin (t : WithTop ℝ≥0) (ht : t ≠ ⊤) : t = ((t.untopD (0 : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0) := by
    rcases t with _ | s
    · exact (ht rfl).elim
    · rfl
  have hs := Kyprianou.Ch03.entranceHit_firstEntranceIsStoppingTime P F X hLev hX.2.1
    (Ici a) (Or.inr isClosed_Ici)
    (fun w => (Kyprianou.Ch03.firstEntranceTime X (Ici a) w).untopD 0)
    (fun w => (Kyprianou.Ch03.firstHittingTime X (Ici a) w).untopD 0)
    (fun _ h => hfin _ (by simpa using h)) (fun _ h => hfin _ (by simpa using h))
  have ht : Kyprianou.Ch09.B1.firstWeakAbove X a = Kyprianou.Ch03.firstEntranceTime X (Ici a) := by
    funext w
    unfold Kyprianou.Ch09.B1.firstWeakAbove Kyprianou.Ch03.firstEntranceTime
    congr 1
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, rfl⟩
  rw [ht]
  exact hs
