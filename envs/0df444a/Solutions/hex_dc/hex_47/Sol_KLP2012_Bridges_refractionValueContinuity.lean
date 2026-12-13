-- Prove2me | solution 1 for KLP2012.Bridges.refractionValueContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:19:30.336307+00:00
-- url     : https://prove2.me/submissions/0216769c-9a53-4cc9-93a8-f0ca80881cc9

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_1a.hex_1d.Thm_RefractedLevy2010_Bridges_localCausalConvolutionContinuous
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q δ φ b : ℝ) (hq : 0≤q) (hb : 0≤b) (W V : ℝ → ℝ)
    (hW : IsScaleFunction X q W) (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V) :
    ContinuousOn (refractionValue V W q δ φ b) (Ici 0) := by
  have hN : ¬(X.BoundedVariation ∧ X.drift≤0) := fun H=>hX.1 ⟨H.1,Or.inl H.2⟩
  have hWc := RefractedLevy2010.Bridges.scaleAbsolutelyContinuous X hN q hq W hW
  obtain ⟨_,hWmon,_⟩ := RefractedLevy2010.Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨_,hVmon,hVn⟩ := RefractedLevy2010.Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  let J := (Ioi b).indicator (deriv W)
  have hJ (R : ℝ) (hR : 0≤R) : IntegrableOn J (Ioc 0 R) := by
    have i := (hWc 0 R le_rfl hR).intervalIntegrable_deriv
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR] at i
    exact i.indicator measurableSet_Ioi
  have hJn (y : ℝ) : 0≤J y := indicator_nonneg (fun _ _=>hWmon.deriv_nonneg) y
  obtain ⟨hi,hC⟩ := RefractedLevy2010.Bridges.localCausalConvolutionContinuous J V
    ((measurable_deriv W).indicator measurableSet_Ioi) hJn hJ hV.2.2.1 hV.1 (hVmon.monotoneOn _) hVn
  have hEq (x : ℝ) (hx : 0≤x) :
      (∫ y in b..x,V (x-y)*deriv W y)=∫ y in Ioi (0:ℝ),J y*V (x-y) := by
    rw [show (fun y=>J y*V (x-y)) = (Ioi b).indicator (fun y=>V (x-y)*deriv W y) from by
      funext y; by_cases h : y∈Ioi b <;> simp [J,h,mul_comm]]
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_comm,Ioi_inter_Ioi,max_eq_right hb]
    by_cases H : b≤x
    · rw [intervalIntegral.integral_of_le H]
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      intro y hy
      rw [hV.1 _ (sub_neg.mpr (lt_of_not_ge (fun hh=>hy.2 ⟨hy.1,hh⟩))),zero_mul]
    · have H' : x≤b := le_of_not_ge H
      have hL : (∫ y in b..x,V (x-y)*deriv W y)=0 := by
        rw [intervalIntegral.integral_of_ge H',neg_eq_zero]
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with z hz
        rw [hV.1 _ (sub_neg.mpr hz.1),zero_mul]
        rfl
      rw [hL]
      symm
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with z hz
      rw [hV.1 _ (sub_neg.mpr (H'.trans_lt hz)),zero_mul]
      rfl
  have hVint : Continuous (fun x=>∫ y in (0:ℝ)..(x-b),V y) := by
    exact (intervalIntegral.continuous_primitive (fun a c=>hVmon.intervalIntegrable (a:=a) (b:=c)) 0).comp
      (continuous_id.sub continuous_const)
  have hConv : ContinuousOn (fun x=>∫ y in b..x,V (x-y)*deriv W y) (Ici 0) :=
    hC.continuousOn.congr hEq
  unfold refractionValue
  exact (hVint.continuousOn.const_mul (-δ)).add
    ((hW.2.2.1.add (hConv.const_mul δ)).div_const _)
