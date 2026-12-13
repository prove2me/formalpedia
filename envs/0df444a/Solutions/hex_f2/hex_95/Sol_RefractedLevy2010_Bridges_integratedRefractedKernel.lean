-- Prove2me | solution 1 for RefractedLevy2010.Bridges.integratedRefractedKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:01:38.293726+00:00
-- url     : https://prove2.me/submissions/3b652367-39bd-4124-ad04-5ea410b601ac

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_32.hex_3f.Thm_RefractedLevy2010_Bridges_bandKernelSplitIntegral
import Theorems.hex_86.hex_c6.Thm_RefractedLevy2010_Bridges_integratedLowerBranch
import Theorems.hex_76.hex_d7.Thm_RefractedLevy2010_Bridges_monotoneNonnegativeIntervals
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_50.hex_08.Thm_RefractedLevy2010_convolution

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q a x : ℝ) (hδ : Standing X δ) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V) :
    (∫ y in Icc 0 a,kernel W V δ b x y) =
      (∫ y in (0 : ℝ)..x,W y)+δ*(∫ y in b..x,V (x-y)*W y) := by
  have hXN : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  obtain ⟨hWm,hWmon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨hVm,hVmon,hVn⟩ := Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  obtain ⟨hWI,hW0⟩ := Bridges.monotoneNonnegativeIntervals W hWm hWmon hWn hW.1
  obtain ⟨hVI,hV0⟩ := Bridges.monotoneNonnegativeIntervals V hVm hVmon hVn hV.1
  have hSplit := Bridges.bandKernelSplitIntegral X hXN q δ b a hq hδ.1.le hb hba
    W V hW hV univ MeasurableSet.univ x ⟨hx,hxa⟩
  by_cases hxb : x ≤ b
  · have h := hSplit.2.2.2 hxb
    simp only [univ_inter] at h
    rw [h,← setIntegral_congr_set Ioc_ae_eq_Icc,← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_comp_sub_left,sub_zero,hW0 _ _ (sub_nonpos.mpr hxb) hx]
    have hZ : (∫ y in b..x,V (x-y)*W y) = 0 := by
      rw [intervalIntegral.integral_of_ge hxb]
      have hZ' : (∫ y in Ioc x b,V (x-y)*W y) = 0 := by
        calc
          _ = ∫ y in Ioc x b,(0 : ℝ) := setIntegral_congr_fun measurableSet_Ioc (fun y hy => by
            change V (x-y)*W y = 0
            rw [hV.1 _ (sub_neg.mpr hy.1),zero_mul])
          _ = 0 := by simp
      rw [hZ',neg_zero]
    rw [hZ,mul_zero,add_zero]
  · have hbx := le_of_not_ge hxb
    have h := hSplit.2.2.1
    simp only [univ_inter] at h
    rw [h,Bridges.integratedLowerBranch X hXN q δ b x hq hb hbx W V hW hV]
    rw [← intervalIntegral.integral_of_le hba,intervalIntegral.integral_comp_sub_left,
      hV0 _ _ (sub_nonpos.mpr hxa) (sub_nonneg.mpr hbx)]
    have hDiv : (∫ y in b..x,V (x-y)*W (y-b)) = ∫ y in (0 : ℝ)..x-b,V (x-b-y)*W y := by
      let F (z : ℝ) := V (x-b-z)*W z
      have he : (fun y => V (x-y)*W (y-b)) = fun y => F (y-b) := by
        funext y
        dsimp [F]
        rw [show x-b-(y-b)=x-y from by ring]
      rw [he,intervalIntegral.integral_comp_sub_right,sub_self]
    have hi1 : IntervalIntegrable (fun y => V (x-y)*W y) volume b x := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul
      · exact hV.2.2.1.comp (by fun_prop) (fun y hy => mem_Ici.mpr (sub_nonneg.mpr (uIcc_of_le hbx ▸ hy).2))
      · exact hW.2.2.1.mono (fun y hy => mem_Ici.mpr (hb.trans (uIcc_of_le hbx ▸ hy).1))
    have hi2 : IntervalIntegrable (fun y => V (x-y)*W (y-b)) volume b x := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul
      · exact hV.2.2.1.comp (by fun_prop) (fun y hy => mem_Ici.mpr (sub_nonneg.mpr (uIcc_of_le hbx ▸ hy).2))
      · exact hW.2.2.1.comp (by fun_prop) (fun y hy => mem_Ici.mpr (sub_nonneg.mpr (uIcc_of_le hbx ▸ hy).1))
    simp_rw [mul_sub,intervalIntegral.integral_sub hi1 hi2]
    rw [mul_sub,hDiv,RefractedLevy2010.convolution X δ hδ q hq W V hW hV _ (sub_nonneg.mpr hbx)]
    have hDone := intervalIntegral.integral_add_adjacent_intervals (hWI 0 (x-b)) (hWI (x-b) x)
    linarith
