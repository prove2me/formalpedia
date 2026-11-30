-- Prove2me | solution 1 for Kyprianou.Ch06.strictPassageStoppedStateInterface
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:56:29.028138+00:00
-- url     : https://prove2.me/submissions/aae8f41a-702f-479c-a564-e27f730f5623

import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_88.hex_c0.Thm_Kyprianou_Ch06_Bridges_entranceEqualsShiftedHitting
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_63.hex_31.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isOpen
import Theorems.hex_60.hex_ee.Thm_Kyprianou_Ch05_levyStoppedTimeStateMeasurableV1
import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Theorems.hex_01.hex_c7.Thm_Kyprianou_Ch06_strictPassageStoppedObservableJointLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- A strict passage in a complete space has the stopped state and fresh-path product law. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hzero : ∀ w, X 0 w = 0) (x : ℝ) :
    let tau := firstEntranceTime X 0 (Ioi x)
    let U : Omega → NNReal × ℝ := fun w => ((tau w).untopD 0,
      if tau w = ⊤ then 0 else X ((tau w).untopD 0) w)
    let V : Omega → NNReal → ℝ := fun w u =>
      X ((tau w).untopD 0 + u) w - X ((tau w).untopD 0) w
    Measurable tau ∧ Measurable U ∧ Measurable V ∧
    let m := P.restrict {w | tau w ≠ ⊤}
    Measure.map (fun w => (U w,V w)) m =
      (Measure.map U m).prod (Measure.map (fun w t => X t w) P) := by
  dsimp only
  let tau := firstEntranceTime X 0 (Ioi x)
  let U : Omega → NNReal × ℝ := fun w => ((tau w).untopD 0,
    if tau w = ⊤ then 0 else X ((tau w).untopD 0) w)
  let V : Omega → NNReal → ℝ := fun w u =>
    X ((tau w).untopD 0 + u) w - X ((tau w).untopD 0) w
  have hY := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  have hEq : (fun t w => if t = 0 then 0 else X t w) = X := by
    funext t w
    by_cases ht : t = 0
    · simp [ht,hzero]
    · simp [ht]
  rw [hEq] at hY
  obtain ⟨F,hF⟩ := Kyprianou.Ch03.completedNaturalFiltrationExistsV1 P X hX.1
  have hTau : tau = Kyprianou.Ch03.firstHittingTime X (Ioi x) := by
    funext w
    simpa only [zero_add] using Kyprianou.Ch06.Bridges.entranceEqualsShiftedHitting X 0 (Ioi x) w
  have hfinite (f : Omega → WithTop NNReal) (w : Omega) (hw : f w ≠ ⊤) :
      f w = (((f w).untopD (0:NNReal) : NNReal) : WithTop NNReal) := by
    cases h : f w with
    | top => exact (hw h).elim
    | coe t => rfl
  have ht : IsStoppingTime F tau := by
    rw [hTau]
    exact Kyprianou.Ch03.entranceHit_firstHittingIsStoppingTime_of_isOpen P F X hY hF
      (Ioi x) isOpen_Ioi _ _
      (fun w hw => hfinite (Kyprianou.Ch03.firstEntranceTime X (Ioi x)) w (by simpa using hw))
      (fun w hw => hfinite (Kyprianou.Ch03.firstHittingTime X (Ioi x)) w (by simpa using hw))
  have htm : Measurable tau := ht.measurable.mono ht.measurableSpace_le le_rfl
  have hUs : Measurable[ht.measurableSpace] U :=
    Kyprianou.Ch05.levyStoppedTimeStateMeasurableV1 P F X hY hF tau ht
  have hUm : Measurable U := hUs.mono ht.measurableSpace_le le_rfl
  have hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t :=
    hX.2.2.2.2.mono (fun _ hw t => (hw t).1)
  have hVm : Measurable V := by
    apply measurable_pi_lambda
    intro u
    apply (aemeasurable_iff_measurable (μ := P)).mp
    exact (Kyprianou.Ch01.aemeasurableRightContinuousRealRandomTimeEvaluation P X hX.1 hr
      (fun w => (tau w).untopD 0 + u) ((htm.untopD 0).add_const u)).sub
      (Kyprianou.Ch01.aemeasurableRightContinuousRealRandomTimeEvaluation P X hX.1 hr
        (fun w => (tau w).untopD 0) (htm.untopD 0))
  refine ⟨htm,hUm,hVm,?_⟩
  exact strictPassageStoppedObservableJointLaw P F X hY hF tau ht
    (fun w => (tau w).untopD 0) (hfinite tau) U hUm
    (fun C hC s => ((ht.measurableSet _).mp (hUs hC)).2 s) hVm
