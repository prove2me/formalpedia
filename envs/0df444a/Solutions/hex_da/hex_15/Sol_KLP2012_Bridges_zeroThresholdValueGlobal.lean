-- Prove2me | solution 1 for KLP2012.Bridges.zeroThresholdValueGlobal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:00:23.543562+00:00
-- url     : https://prove2.me/submissions/7c09b4a2-1fe6-49b8-83bf-f6dace08afb4

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_27.hex_99.Thm_KLP2012_Bridges_zeroThresholdValue
import Theorems.hex_b7.hex_8c.Thm_KLP2012_Bridges_valueBelowThreshold
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ q p r : ℝ) (hδ : KLP2012.Standing X δ) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : KLP2012.IsScale (fun θ=>X.ψ θ-δ*θ) q V)
    (hp : KLP2012.IsRoot X.ψ q p)
    (hr : KLP2012.IsRoot (fun θ=>X.ψ θ-δ*θ) q r) :
    KLP2012.refractionValue V W q δ r 0 = fun x=> (δ/r)*V x+(-δ)*Wbar V x := by
  funext x
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [KLP2012.Bridges.valueBelowThreshold W V q δ r 0 x hV.1 hx.le,
      hW.1 x hx,hV.1 x hx,
      (Noba2018.Periodic.Bridges.scalePrimitiveCausal V hV.1 hV.2.1 hV.2.2.2.1).2.2.1 x hx]
    ring
  · subst x
    simp only [KLP2012.refractionValue,sub_zero,intervalIntegral.integral_same,mul_zero,add_zero,
      zero_add,Wbar]
    obtain ⟨hp0,hpr,_,_,_,hT,_⟩ :=
      RefractedLevy2010.Bridges.rootTiltScalesAndTails X δ 0 q hδ le_rfl hq W V hW hV p r hp hr
    have hr0 := hp0.trans hpr
    have hR : X.ψ r-q=δ*r := by
      have H := hr.1.2
      change X.ψ r-δ*r=q at H
      linarith
    have hQ : q < X.ψ r := by linarith [mul_pos hδ.1 hr0]
    have hXI : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) :=
      fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
    have hWI : IntegrableOn (fun z=>Real.exp (-r*z)*W z) (Ioi 0) := by
      simpa only [neg_mul] using (hW.2.2.2.2 r hr0.le hQ).1
    have hL : RefractedLevy2010.tailLaplace W r 0=(δ*r)⁻¹ := by
      simpa only [RefractedLevy2010.tailLaplace,neg_mul,hR] using (hW.2.2.2.2 r hr0.le hQ).2
    have hC := (RefractedLevy2010.Bridges.scaleDerivativeTailFormula X hXI q hq.le W hW 0 r le_rfl hr0 hWI).2
    rw [hL,mul_zero,Real.exp_zero,one_mul] at hC
    have hH : KLP2012.hFunction V W q δ r 0 = r*RefractedLevy2010.tailLaplace (deriv W) r 0 := by
      simp [KLP2012.hFunction,RefractedLevy2010.tailLaplace]
    obtain ⟨Y,_,hσ,hν,hΨ,hd⟩ := RefractedLevy2010.Bridges.subtractDeterministicDrift X δ
    have hB : Y.BoundedVariation ↔ X.BoundedVariation := by
      unfold SpectrallyNegativeLevy.BoundedVariation
      rw [hσ,hν]
    have hYI : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := by
      rintro ⟨hBY,hny⟩
      rw [hd] at hny
      linarith [hδ.2 (hB.mp hBY)]
    have hVY : IsScaleFunction Y q V := by
      refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1, ?_⟩
      intro θ hθ hh
      simpa only [hΨ,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hΨ] using hh)
    have hW0 := RefractedLevy2010.Bridges.scaleOriginExactWithoutStanding X hXI q hq.le W hW
    have hV0 := RefractedLevy2010.Bridges.scaleOriginExactWithoutStanding Y hYI q hq.le V hVY
    rw [hB,hd] at hV0
    rw [hH,hW0,hV0]
    rw [hW0] at hC
    by_cases hBV : X.BoundedVariation
    · simp only [if_pos hBV] at hC ⊢
      rw [hC]
      have hδ0 := hδ.1.ne'
      have hrz := hr0.ne'
      have hdiff := (sub_pos.mpr (hδ.2 hBV)).ne'
      have hc := (hδ.1.trans (hδ.2 hBV)).ne'
      field_simp <;> ring
    · simp [hBV]
  · rw [KLP2012.Bridges.zeroThresholdValue X δ x q r hδ hx hq W V hW hV hr]
    unfold Wbar
    ring
