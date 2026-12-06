-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:33:16.076176+00:00
-- url     : https://prove2.me/submissions/e757e05a-9914-49e7-b47e-f11f48955a25

import Definitions.hex_d3.hex_d2.Def_Kyprianou_Ch09_SourceVerification
import Theorems.hex_3f.hex_44.Thm_Kyprianou_Ch09_admissibleStoppedGainUpperV1

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch09
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution : Kyprianou.Ch09.verificationLemma := by
  intro Ω m P hP F X q G vstar τstar terminal hModel hq hG hGpos hTerminal hCandidate hLower hRC hSuper x
  have hXm (t : ℝ≥0) : AEMeasurable (X t) P := by
    have h := (hModel.1.stationary_increments 0 t).aemeasurable_snd
    have he : LevyFoundations.increment X 0 t = X t := by
      funext w
      unfold LevyFoundations.increment
      rw [hModel.1.start_zero]
      exact sub_zero _
    rwa [he] at h
  have hXr : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => X s w) (Ici t) t := by
    filter_upwards [hModel.1.cadlag_ae] with w hw
    exact fun t => (hw t).1
  have hZ0 : (∫ w, Real.exp (-q*(0:ℝ)) * vstar (x+X 0 w) ∂P) = vstar x := by
    simp [hModel.1.start_zero, measureReal_def]
  have hbound (τ : Ω → WithTop ℝ≥0) (hτ : B1.AdmissibleStop F τ) :
      (∫ w, B1.stoppedGain X G q x (terminal x) τ w ∂P) ≤ vstar x := by
    rw [← hZ0]
    exact (Kyprianou.Ch09.admissibleStoppedGainUpperV1 P F X G vstar x q τ hτ
      (terminal x) hXm hXr hG hGpos hLower (hTerminal x) (hRC x) (hSuper x)).2
  unfold B1.optionValue
  apply IsGreatest.csSup_eq
  refine ⟨⟨τstar x,(hCandidate x).1,(hCandidate x).2⟩, ?_⟩
  rintro z ⟨τ,hτ,rfl⟩
  exact hbound τ hτ
