-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvCreepingOriginCancellation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:10:03.976465+00:00
-- url     : https://prove2.me/submissions/54a8b3ad-a7fd-45e5-8dc0-443cdb2e8aff

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_6a.hex_63.Thm_RefractedLevy2010_Bridges_negativeTailHazardLocalContinuity
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_f4.hex_08.Thm_RefractedLevy2010_Bridges_boundedVariationTailAtOrigin
import Theorems.hex_c4.hex_7c.Thm_RefractedLevy2010_Bridges_bvScaleOriginExact
import Theorems.hex_9f.hex_a0.Thm_RefractedLevy2010_Bridges_negativeTailHazardIdentification
import Theorems.hex_1d.hex_ee.Thm_RefractedLevy2010_Bridges_refractedCreepingTailCoefficient
import Theorems.hex_d7.hex_3c.Thm_RefractedLevy2010_Bridges_positiveScaleShiftLaplace
import Theorems.hex_55.hex_77.Thm_RefractedLevy2010_Bridges_negativeTailScaleKernelLaplaceWithProduct
import Theorems.hex_b7.hex_0b.Thm_RefractedLevy2010_Bridges_negativeTailExponentDifference
import Theorems.hex_71.hex_eb.Thm_RefractedLevy2010_Bridges_refractedJumpHazardBelowThreshold
import Theorems.hex_dd.hex_df.Thm_RefractedLevy2010_Bridges_jumpTailLIntegralToReal
import Theorems.hex_1d.hex_41.Thm_RefractedLevy2010_Bridges_positiveScaleZLaplace
import Theorems.hex_92.hex_80.Thm_RefractedLevy2010_Bridges_weightedACTailParts
import Theorems.hex_72.hex_cf.Thm_RefractedLevy2010_Bridges_hazardPrimitiveRegularity
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q r B : ℝ) (hδ : Standing X δ) (hb : 0≤b) (hq : 0<q) (hr : 0<r)
    (hBV : X.BoundedVariation) (hψ : X.ψ r-q=δ*r) (hRay : ∀ θ>B,q<X.ψ θ)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hDen : tailLaplace (deriv W) r b≠0)
    (hDn : ∀ᵐ y ∂(volume : Measure ℝ),0≤downDensity W V δ b r 0 y)
    (hLip : ∀ a b,0<a → a≤b → ∃ K : ℝ≥0,LipschitzOnWith K W (Icc a b))
    (hAC : ∀ s t : ℝ, 0 ≤ s → s ≤ t → AbsolutelyContinuousOnInterval W s t) :
    z W V q δ b 0 - q*tailLaplace W r b/tailLaplace (deriv W) r b*w W V δ b 0 0 -
      (∫⁻ y,ENNReal.ofReal (downDensity W V δ b r 0 y)*X.ν (Iio 0 ∩ {z | y+z<0})).toReal=0 := by
  classical
  let ν := X.ν
  let A (y : ℝ) := (ν (Iio (-y))).toReal
  let f (z y : ℝ) := Real.exp (-r*y)*W z-W (z-y)
  let H (z : ℝ) := ∫ y in Ioi (0:ℝ),f z y*A y
  let a := X.ψ r/r
  let F (z : ℝ) := Z W q z-a*W z
  let D := tailLaplace (deriv W) r b
  let E (z : ℝ) := q*W z-a*deriv W z
  have hν : IsLevyMeasure ν :=
    ⟨measure_mono_null (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl)) X.ν_Ici,X.ν_integrable⟩
  letI := hν.sigmaFinite
  have hd : 0<X.drift := hδ.1.trans (hδ.2 hBV)
  have hX : ¬(X.BoundedVariation ∧ X.drift≤0) := fun h=>hd.not_ge h.2
  obtain ⟨hWm,hMon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  have hW0 := Bridges.bvScaleOriginExact X q hq.le hBV hd W hW
  have hQ : q<X.ψ r := by linarith [mul_pos hδ.1 hr]
  have hRW : IntegrableOn (fun z=>Real.exp (-r*z)*W z) (Ioi 0) := by
    simpa only [neg_mul] using (hW.2.2.2.2 r hr.le hQ).1
  have hRB := hRW.mono_set (Ioi_subset_Ioi hb)
  have hRD := (Bridges.scaleDerivativeTailFormula X hX q hq.le W hW b r hb hr hRB).1
  have hmA : Measurable A := by
    let Q := {p : ℝ × ℝ | p.2 < -p.1}.indicator (fun _ => (1:ℝ≥0∞))
    have hQ : Measurable Q := measurable_const.indicator (measurableSet_lt measurable_snd measurable_fst.neg)
    have eq (y : ℝ) : (∫⁻ z,Q (y,z) ∂ν)=ν (Iio (-y)) := by
      change (∫⁻ z,(Iio (-y)).indicator (fun _ => (1:ℝ≥0∞)) z ∂ν)=_
      rw [lintegral_indicator measurableSet_Iio,setLIntegral_const,one_mul]
    dsimp only [A]
    simp_rw [← eq]
    exact hQ.lintegral_prod_right'.ennreal_toReal
  have hFp : ∀ z>0,H z=F z := by
    simpa only [hBV.1,zero_pow (by decide : (2:ℕ)≠0),zero_div,zero_mul,sub_zero] using
      Bridges.negativeTailHazardIdentification X hX q r B hq.le hr hRay W hW hLip
      (by simp [hBV.1,continuousOn_const]) (by simp [hBV.1])
  obtain ⟨hI0,hL0⟩ := Bridges.boundedVariationTailAtOrigin X hBV r hr
  have hK0 : IntegrableOn (fun y=>f 0 y*A y) (Ioi 0) := by
    apply (hI0.mul_const (W 0)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
    dsimp only [f]
    rw [zero_sub,hW.1 _ (neg_neg_of_pos (mem_Ioi.mp hy)),sub_zero]
    ring
  have hH0 : H 0=F 0 := by
    dsimp only [H,F]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun y=>Real.exp (-r*y)*A y*W 0)
      (fun y hy=>by dsimp only [f]; rw [zero_sub,hW.1 _ (neg_neg_of_pos (mem_Ioi.mp hy)),sub_zero]; ring),
      integral_mul_const,hL0,Z,intervalIntegral.integral_same,mul_zero,add_zero,hW0]
    dsimp only [a]
    field_simp
  have hF (z : ℝ) (hz : 0≤z) : H z=F z := by
    rcases eq_or_lt_of_le hz with rfl|h
    · exact hH0
    · exact hFp z h
  have hAtB : IntegrableOn (fun y=>f b y*A y) (Ioi 0) := by
    rcases eq_or_lt_of_le hb with rfl|hb'
    · exact hK0
    · exact (Bridges.negativeTailHazardLocalContinuity W A r hr hWm hmA hWn
        (fun _=>ENNReal.toReal_nonneg) hW.1 hMon (hW.2.2.1.mono Ioi_subset_Ici_self) hLip
        (Bridges.negativeTailExponentDifference X r (r+1) hr (by linarith)).1).1 b hb'
  have hI := (Bridges.negativeTailExponentDifference X r (r+r) hr (by linarith)).1
  obtain ⟨hProd,hHI,_⟩ := Bridges.negativeTailScaleKernelLaplaceWithProduct W A hWm hmA hWn
    (fun _=>ENNReal.toReal_nonneg) hW.1 hMon r r hr hr hRW hI hI
  have hProd' : Integrable (fun p : ℝ × ℝ=>Real.exp (-r*p.1)*f p.1 p.2*A p.2)
      ((volume.restrict (Ioi b)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply hProd.mono_measure
    simp_rw [Measure.prod_restrict]
    exact Measure.restrict_mono_set _ (Set.prod_mono (Ioi_subset_Ioi hb) Subset.rfl)
  have hTail (y : ℝ) (hy : 0<y) (hby : y≠b) :
      Real.exp (-r*y)*D-
        (if b≤y then Real.exp (-r*y)/δ else tailLaplace (fun z=>deriv W (z-y)) r b) =
      r*(∫ z in Ioi b,Real.exp (-r*z)*f z y)-Real.exp (-r*b)*f b y := by
    have hC := Bridges.refractedCreepingTailCoefficient X hX δ q r b y hδ.1 hq.le hr hb hy.le hby hψ W hW
    dsimp only at hC
    have hA' : IntegrableOn (fun z=>Real.exp (-r*z)*W (z-y)) (Ioi b) :=
      (Bridges.positiveScaleShiftLaplace W hW.1 r y hy.le hRW).1.mono_set (Ioi_subset_Ioi hb)
    simp_rw [f,mul_sub,show ∀ z,Real.exp (-r*z)*(Real.exp (-r*y)*W z)=
      Real.exp (-r*y)*(Real.exp (-r*z)*W z) by intro; ring]
    rw [integral_sub (hRB.const_mul _) hA',integral_const_mul,hC]
    have hD₀ := (Bridges.scaleDerivativeTailFormula X hX q hq.le W hW b r hb hr hRB).2
    dsimp only [D]
    rw [hD₀]
    unfold tailLaplace
    ring
  obtain ⟨hXi,hXE⟩ := Bridges.refractedJumpHazardBelowThreshold W V A δ b r 0 hb hW.1 hV.1
    hTail hDen hAtB hK0 hProd'
  rw [Bridges.jumpTailLIntegralToReal ν hν (downDensity W V δ b r 0)
    (fun y hy=>by simp [downDensity,not_le.mpr hy]) hDn hXi,hXE]
  change z W V q δ b 0 - q*tailLaplace W r b/D*w W V δ b 0 0 -
    (H 0 - w W V δ b 0 0/D*((r*∫ z in Ioi b,Real.exp (-r*z)*H z)-Real.exp (-r*b)*H b))=0
  rw [hH0,hF b hb]
  have hI' : ∀ t≥b, AbsolutelyContinuousOnInterval F b t := by
    have hh := (Bridges.hazardPrimitiveRegularity W q a 0 b hb hMon hW.2.2.1
       (fun t ht=>hAC b t hb ht) (by simp) (by simp)).1
    simpa [F] using hh
  have hFI : IntegrableOn (fun z=>Real.exp (-r*z)*F z) (Ioi b) := by
    apply (hHI.mono_set (Ioi_subset_Ioi hb)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with z hz
    change Real.exp (-r*z)*H z=Real.exp (-r*z)*F z
    rw [hF z (hb.trans (mem_Ioi.mp hz).le)]
  have hFE : deriv F =ᵐ[(volume : Measure ℝ).restrict (Ioi b)] E := by
    have H := (Bridges.hazardPrimitiveRegularity W q a 0 b hb hMon hW.2.2.1
      (fun t ht=>hAC b t hb ht) (by simp) (by simp)).2
    have h := H.filter_mono (ae_mono (Measure.restrict_mono_set _ (Ioi_subset_Ioi hb)))
    simpa only [zero_mul,sub_zero,F,E] using h
  have hEInt : IntegrableOn (fun z=>Real.exp (-r*z)*E z) (Ioi b) := by
    simp_rw [E,mul_sub,show ∀ z,Real.exp (-r*z)*(q*W z)=q*(Real.exp (-r*z)*W z) by intro; ring,
      show ∀ z,Real.exp (-r*z)*(a*deriv W z)=a*(Real.exp (-r*z)*deriv W z) by intro; ring]
    exact (hRB.const_mul q).sub (hRD.const_mul a)
  have fe : (fun z=>Real.exp (-r*z)*deriv F z) =ᵐ[volume.restrict (Ioi b)] fun z=>Real.exp (-r*z)*E z := hFE.mono fun z h=>congrArg (fun θ=>Real.exp (-r*z)*θ) h
  have hT : r*(∫ z in Ioi b,Real.exp (-r*z)*H z)-Real.exp (-r*b)*F b =
      q*tailLaplace W r b-a*D := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun z=>Real.exp (-r*z)*F z)
      (fun z hz=>by rw [hF z (hb.trans (mem_Ioi.mp hz).le)]),
      ← Bridges.weightedACTailParts F r b hI' hFI (hEInt.congr fe.symm),integral_congr_ae fe]
    simp_rw [E,mul_sub,show ∀ z,Real.exp (-r*z)*(q*W z)=q*(Real.exp (-r*z)*W z) by intro; ring,
      show ∀ z,Real.exp (-r*z)*(a*deriv W z)=a*(Real.exp (-r*z)*deriv W z) by intro; ring]
    rw [integral_sub (hRB.const_mul q) (hRD.const_mul a),integral_const_mul,integral_const_mul]
    rfl
  have hZ (G : ℝ → ℝ) : (∫ z in b..(0:ℝ),V (-z)*G z)=0 := by
    rw [intervalIntegral.integral_of_ge hb,neg_eq_zero]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with z hz
    change V (-z)*G z=0
    rw [hV.1 _ (neg_neg_of_pos hz.1),zero_mul]
  rw [hT]
  simp only [w,z,Z,zero_sub,hZ,neg_zero,intervalIntegral.integral_same,mul_zero,add_zero,
    F,sub_zero]
  change 1-q*tailLaplace W r b/D*W 0-(1-a*W 0-W 0/D*(q*tailLaplace W r b-a*D))=0
  have hDen' : D≠0 := hDen
  field_simp
  ring
