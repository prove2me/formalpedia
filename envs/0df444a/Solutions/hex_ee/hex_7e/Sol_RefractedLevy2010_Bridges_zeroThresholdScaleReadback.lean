-- Prove2me | solution 1 for RefractedLevy2010.Bridges.zeroThresholdScaleReadback
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:05:36.912379+00:00
-- url     : https://prove2.me/submissions/bcd3a2f1-dc49-47f2-ad2f-d2c448553434

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_50.hex_08.Thm_RefractedLevy2010_convolution
import Theorems.hex_53.hex_b1.Thm_RefractedLevy2010_Bridges_reflectedAbsolutelyContinuous
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q r x : ℝ) (hδ : Standing X δ) (hq : 0≤q) (hr : 0<r) (hx : 0<x)
    (hrψ : X.ψ r-q=δ*r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hWc : AbsolutelyContinuousOnInterval W 0 x) (hVc : AbsolutelyContinuousOnInterval V 0 x)
    (hConv : V x=W x+δ*(V 0*W x+(∫ z in (0:ℝ)..x,deriv V z*W (x-z)))) :
    let C := tailLaplace (deriv W) r 0
    z W V q δ 0 x=Z V q x ∧
    C=δ⁻¹-W 0 ∧ w W V δ 0 x 0=(1-δ*W 0)*V x ∧
    tailLaplace W r 0=(δ*r)⁻¹ := by
  intro C
  have hX : ¬(X.BoundedVariation ∧ X.drift≤0) := fun h => (hδ.1.trans (hδ.2 h.1)).not_ge h.2
  have hQ : q<X.ψ r := by linarith [mul_pos hδ.1 hr]
  have hI : IntegrableOn (fun z=>Real.exp (-r*z)*W z) (Ioi 0) := by
    simpa only [neg_mul] using (hW.2.2.2.2 r hr.le hQ).1
  have hL : tailLaplace W r 0=(δ*r)⁻¹ := by
    simpa only [tailLaplace,neg_mul,hrψ] using (hW.2.2.2.2 r hr.le hQ).2
  have hC : C=δ⁻¹-W 0 := by
    dsimp only [C]
    rw [(Bridges.scaleDerivativeTailFormula X hX q hq W hW 0 r le_rfl hr hI).2,hL,mul_zero,Real.exp_zero,one_mul]
    congr 1
    field_simp
  refine ⟨?_,hC,?_,hL⟩
  · unfold z Z
    rw [show δ*q*(∫ y in (0:ℝ)..x,V (x-y)*W y)=q*(δ*(∫ y in (0:ℝ)..x,V (x-y)*W y)) by ring,
      RefractedLevy2010.convolution X δ hδ q hq W V hW hV x hx.le]
    ring
  · let A (z : ℝ) := V (x-z)
    have hA : AbsolutelyContinuousOnInterval A 0 x :=
      Bridges.reflectedAbsolutelyContinuous V 0 x x hx.le (by simpa only [sub_self,sub_zero] using hVc)
    have hAd (z : ℝ) : deriv A z=-deriv V (x-z) := deriv_comp_const_sub V x z
    have hP := hA.integral_mul_deriv_eq_deriv_mul hWc
    simp_rw [hAd,neg_mul,intervalIntegral.integral_neg] at hP
    have hS : (∫ z in (0:ℝ)..x,deriv V (x-z)*W z)=∫ z in (0:ℝ)..x,deriv V z*W (x-z) := by
      let h (z : ℝ) := deriv V z*W (x-z)
      have E : (fun z=>deriv V (x-z)*W z)=fun z=>h (x-z) := by
        funext z; dsimp [h]; rw [sub_sub_cancel]
      rw [E,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
    unfold w
    simp only [sub_zero,A,sub_self,sub_neg_eq_add] at hP ⊢
    rw [hP,hS]
    have hO : (1-δ*W 0)*V x=V x-δ*(V x*W 0) := by ring
    rw [hO,hConv]
    ring
