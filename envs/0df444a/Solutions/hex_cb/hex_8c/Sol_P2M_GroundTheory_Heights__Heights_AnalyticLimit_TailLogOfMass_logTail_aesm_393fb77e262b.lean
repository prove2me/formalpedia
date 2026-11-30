-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_logTail_aesm_393fb77e262b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:06:28.985299+00:00
-- url     : https://prove2.me/submissions/5b51f36f-4e2f-45c9-892d-30be557276e9

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Definitions.hex_c9.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMass
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {Yo : Set X} {r : X → ℝ}
  {th : LocPot X} {u : Fin D → X → ℝ}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
theorem _root_.solution (hYo : IsOpen Yo) (hr : ContinuousOn r Yo) (R : ℝ) (hR : 0 < R)
    (k : Fin A.n) :
    AEStronglyMeasurable
      (fun y => (tail Yo r R).indicator (fun x => Real.log (r x)) ((A.chart k).symm y))
      (volume.restrict (A.chart k).target) := by
  set U := (A.chart k).target ∩ (A.chart k).symm ⁻¹' Yo with hUdef
  have hU : IsOpen U := (A.chart k).isOpen_inter_preimage_symm hYo
  have hF : ContinuousOn (fun y => r ((A.chart k).symm y)) U :=
    hr.comp ((A.chart k).continuousOn_symm.mono inter_subset_left) fun y hy => hy.2
  set Ms := U ∩ (fun y => r ((A.chart k).symm y)) ⁻¹' Ici R with hMs
  have hM : MeasurableSet Ms := by
    have ho := hF.isOpen_inter_preimage hU (isOpen_Iio (a := R))
    have e : Ms = U \ (U ∩ (fun y => r ((A.chart k).symm y)) ⁻¹' Iio R) := by
      ext y
      constructor
      · rintro ⟨hu, hge⟩
        exact ⟨hu, fun hm => (not_le.2 (show r ((A.chart k).symm y) < R from hm.2))
          (show R ≤ r ((A.chart k).symm y) from hge)⟩
      · rintro ⟨hu, hn⟩
        exact ⟨hu, show R ≤ r ((A.chart k).symm y) from not_lt.1 fun hlt => hn ⟨hu, hlt⟩⟩
    rw [e]
    exact hU.measurableSet.diff ho.measurableSet
  have hlog : ContinuousOn (fun y => Real.log (r ((A.chart k).symm y))) Ms :=
    (hF.mono inter_subset_left).log fun y hy => by
      have : R ≤ r ((A.chart k).symm y) := hy.2
      exact (by linarith : (0 : ℝ) < _).ne'
  have hcongr : (fun y => (tail Yo r R).indicator (fun x => Real.log (r x)) ((A.chart k).symm y))
      =ᵐ[volume.restrict (A.chart k).target]
        Ms.indicator fun y => Real.log (r ((A.chart k).symm y)) := by
    refine ae_restrict_of_forall_mem (A.chart k).open_target.measurableSet fun y hyt => ?_
    show (tail Yo r R).indicator (fun x => Real.log (r x)) ((A.chart k).symm y) = _
    by_cases hc : (A.chart k).symm y ∈ tail Yo r R
    · rw [indicator_of_mem hc, indicator_of_mem (show y ∈ Ms from ⟨⟨hyt, hc.1⟩, hc.2⟩)]
    · rw [indicator_of_notMem hc,
        indicator_of_notMem (show y ∉ Ms from fun hm => hc ⟨hm.1.2, hm.2⟩)]
  exact ((aestronglyMeasurable_indicator_iff hM).2 (hlog.aestronglyMeasurable hM)).congr
    hcongr.symm
end GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
