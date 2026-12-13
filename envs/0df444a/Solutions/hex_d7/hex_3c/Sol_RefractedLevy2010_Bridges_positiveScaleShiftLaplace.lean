-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positiveScaleShiftLaplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:40:56.67733+00:00
-- url     : https://prove2.me/submissions/a41e5bd1-af6f-485e-884c-1e9b7ee77036

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal
noncomputable section

theorem solution (W : ℝ → ℝ) (hW : ∀ x<0,W x=0)
    (θ y : ℝ) (hy : 0≤y)
    (hI : IntegrableOn (fun x => Real.exp (-θ*x)*W x) (Ioi 0)) :
    IntegrableOn (fun x => Real.exp (-θ*x)*W (x-y)) (Ioi 0) ∧
    tailLaplace (fun x => W (x-y)) θ 0 = Real.exp (-θ*y)*tailLaplace W θ 0 := by
  let f (x : ℝ) := Real.exp (-θ*x)*W x
  have hA : f =ᵐ[volume.restrict (Ioi (-y))] (Ioi (0:ℝ)).indicator f := by
    have hz : ∀ᵐ x ∂(volume.restrict (Ioi (-y))), x ≠ (0:ℝ) := by
      apply (ae_restrict_of_ae (μ := (volume : Measure ℝ)))
      exact ae_iff.mpr (by simp)
    filter_upwards [hz] with x hx
    by_cases h : 0<x
    · exact (indicator_of_mem h _).symm
    · rw [indicator_of_notMem (show x∉Ioi (0:ℝ) from h)]
      exact mul_eq_zero_of_right _ (hW x (lt_of_le_of_ne (le_of_not_gt h) hx))
  have hs : Ioi (0:ℝ) ⊆ Ioi (-y) := Ioi_subset_Ioi (neg_nonpos.mpr hy)
  have hh : ((volume : Measure ℝ).restrict (Ioi (-y))).restrict (Ioi 0) = volume.restrict (Ioi 0) := by
    rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr hs]
  have hI' : IntegrableOn f (Ioi (-y)) := by
    apply Integrable.congr _ hA.symm
    rw [integrable_indicator_iff measurableSet_Ioi]
    change Integrable f (((volume : Measure ℝ).restrict (Ioi (-y))).restrict (Ioi 0))
    rwa [hh]
  have hF : tailLaplace W θ (-y)=tailLaplace W θ 0 := by
    change (∫ x in Ioi (-y), f x) = ∫ x in Ioi (0:ℝ),f x
    rw [integral_congr_ae hA,integral_indicator measurableSet_Ioi,hh]
  obtain ⟨hT,hE⟩ := Bridges.translateTailLaplace W θ (-y) 0 (by simpa only [add_zero] using hI')
  have hchange : (fun x => W (-y+x))=(fun x => W (x-y)) := by
    funext x; congr 1; ring
  rw [hchange,add_zero,hF, mul_neg,← neg_mul] at hE
  refine ⟨?_,hE⟩
  convert hT using 3
  congr 1
  ring
