-- Prove2me | solution 1 for RefractedLevy2010.Bridges.theorem6BandFromStrongApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:56:57.766261+00:00
-- url     : https://prove2.me/submissions/872e69ed-a23b-4f4f-aa49-884a257f0073

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_c8.hex_54.Thm_RefractedLevy2010_cor22
import Theorems.hex_58.hex_17.Thm_RefractedLevy2010_Bridges_bandAtStableClocksFromStrongApproximation
import Theorems.hex_c2.hex_26.Thm_RefractedLevy2010_Bridges_genericTwoSidedClockLimits
import Theorems.hex_47.hex_b2.Thm_RefractedLevy2010_Bridges_genericOutwardBarrierSequence
import Theorems.hex_3a.hex_56.Thm_RefractedLevy2010_Bridges_outerBandClockLimit
import Theorems.hex_05.hex_6b.Thm_RefractedLevy2010_Bridges_refractedSpatialShift
import Theorems.hex_09.hex_98.Thm_RefractedLevy2010_Bridges_hasDensityTranslateBack
import Theorems.hex_b3.hex_ed.Thm_RefractedLevy2010_Bridges_killedDensityLimitFromIntervals
import Theorems.hex_79.hex_f9.Thm_RefractedLevy2010_Bridges_movingOutwardBandDensityLimit
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 600000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous] (hC : ∀ A : Set Ω,P A=0 → MeasurableSet[𝓕 0] A)
    (δ b a x q : ℝ) (hδ : Standing X δ) (hq : 0<q)
    (hUBV : ¬ X.BoundedVariation) (ha : 0<a) (hb : 0≤b) (hba : b≤a)
    (hx : 0≤x) (hxa : x≤a)
    (𝓕n : ℕ → Filtration ℝ≥0 mΩ) [∀ n,(𝓕n n).IsRightContinuous]
    (hCn : ∀ n (A : Set Ω),P A=0 → MeasurableSet[𝓕n n 0] A)
    (Xn : ∀ n,SpectrallyNegativeLevy P (𝓕n n)) (hA : StrongApprox X Xn δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (Un : ℕ → ℝ≥0 → Ω → ℝ) (hUn : ∀ n,IsSolution (Xn n) δ b x (Un n))
    (hUoc : UniformOnCompacts P Un U)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V) :
    HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω)) (bandDensity W V δ b a x) := by
  letI := X.isProbability
  have hMeas (r : ℝ) : Measurable (upper U r) ∧ Measurable (lower U r) := by
    obtain ⟨h₁,h₂⟩ := Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 r
    have H (T : Ω → ℝ≥0∞) (h : IsStoppingTime 𝓕 (fun ω => (T ω : WithTop ℝ≥0))) :
        Measurable T := by
      apply measurable_of_Iic
      intro t
      induction t using ENNReal.recTopCoe with
      | top => simp
      | coe t => exact (𝓕.le t) _ (h t)
    exact ⟨H _ h₁,H _ h₂⟩
  obtain ⟨Bₗ,Bᵤ,hₗ,hᵤ,hGen⟩ := Bridges.genericTwoSidedClockLimits P U Un
    (fun r => (hMeas r).1.aemeasurable) (fun r => (hMeas r).2.aemeasurable) hUoc
  obtain ⟨e,he,heL,hG⟩ := Bridges.genericOutwardBarrierSequence Bₗ Bᵤ hₗ hᵤ 0 a
  let T (ω : Ω) := min (lower U 0 ω) (upper U a ω)
  let Tn (k : ℕ) (ω : Ω) := min (lower U (-e k) ω) (upper U (a+e k) ω)
  let fn (k : ℕ) (y : ℝ) := bandDensity W V δ (b+e k) (a+2*e k) (x+e k) (y+e k)
  have hDen (k : ℕ) : HasDensity P U q (Tn k) (fn k) := by
    obtain ⟨hE,hGl,hGu⟩ := hG k
    obtain ⟨hU',hUclock,hUshift⟩ := Bridges.refractedSpatialShift X δ b x (e k) U hU
    have hUn' (n : ℕ) := Bridges.refractedSpatialShift (Xn n) δ b x (e k) (Un n) (hUn n)
    have hSl : lower (fun t ω => U t ω+e k) 0=lower U (-e k) := by
      simpa only [neg_add_cancel] using (hUclock (-e k)).2
    have hSu : upper (fun t ω => U t ω+e k) (a+2*e k)=upper U (a+e k) := by
      convert (hUclock (a+e k)).1 using 2 <;> ring
    have hSln (n : ℕ) : lower (fun t ω => Un n t ω+e k) 0=lower (Un n) (-e k) := by
      simpa only [neg_add_cancel] using ((hUn' n).2.1 (-e k)).2
    have hSun (n : ℕ) : upper (fun t ω => Un n t ω+e k) (a+2*e k)=upper (Un n) (a+e k) := by
      convert ((hUn' n).2.1 (a+e k)).1 using 2 <;> ring
    have hCl : ∀ᵐ ω ∂P,Tendsto (fun n => min (lower (fun t ω => Un n t ω+e k) 0 ω)
        (upper (fun t ω => Un n t ω+e k) (a+2*e k) ω)) atTop
      (𝓝 (min (lower (fun t ω => U t ω+e k) 0 ω) (upper (fun t ω => U t ω+e k) (a+2*e k) ω))) := by
      simp_rw [hSl,hSu,hSln,hSun]
      have H := hGen (-e k) (by simpa only [zero_sub] using hGl) (a+e k) hGu
      exact H.mono fun _ h => h.1.min h.2
    have hs := Bridges.bandAtStableClocksFromStrongApproximation X hC δ (b+e k) (a+2*e k) (x+e k) q
      hδ hq hUBV (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      𝓕n hCn Xn hA (fun t ω => U t ω+e k) hU' (fun n t ω => Un n t ω+e k)
      (fun n => (hUn' n).1) W V hW hV hCl
    simp only [hSl,hSu] at hs
    exact Bridges.hasDensityTranslateBack P U _ q (Tn k) (e k) _ hs (hUshift q (Tn k))
  have hXno : ¬ (X.BoundedVariation ∧ X.drift≤0) := fun H => hUBV H.1
  obtain ⟨Y,_,hσ,hν,hψ,hdY⟩ := Bridges.subtractDeterministicDrift X δ
  have hYUBV : ¬ Y.BoundedVariation := by
    simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using hUBV
  have hYno : ¬ (Y.BoundedVariation ∧ Y.drift≤0) := fun H => hYUBV H.1
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro t ht H
    simpa only [hψ,neg_mul] using hV.2.2.2.2 t ht (by simpa only [hψ] using H)
  have hWzero : W 0=0 := by
    simpa only [if_neg hUBV] using Bridges.scaleOriginExactWithoutStanding X hXno q hq.le W hW
  have hVzero : V 0=0 := by
    simpa only [if_neg hYUBV] using Bridges.scaleOriginExactWithoutStanding Y hYno q hq.le V hVY
  have hCont (F : ℝ → ℝ) (h0 : ∀ x<0,F x=0) (hF : ContinuousOn F (Ici 0)) (hz : F 0=0) :
      Continuous F := by
    have hE : F = fun t => F (max 0 t) := by
      funext t
      rcases le_or_gt 0 t with ht|ht
      · simp [max_eq_right ht]
      · simp [max_eq_left ht.le,h0 _ ht,hz]
    rw [hE]
    exact hF.comp_continuous (continuous_const.max continuous_id) (fun t => mem_Ici.mpr (le_max_left (0:ℝ) t))
  obtain ⟨_,hWm,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨_,hVm,hVn⟩ := Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  have hD (L : ℝ) (hL : 0≤L) : IntegrableOn (deriv W) (Ioc 0 L) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp
      (Bridges.scaleAbsolutelyContinuous X hXno q hq.le W hW 0 L le_rfl hL).intervalIntegrable_deriv
  obtain ⟨hLim,C,hCp,hB⟩ := Bridges.movingOutwardBandDensityLimit X δ b a x q hδ hq.le hUBV
    ha hb hba hx hxa W V hW hV (hCont W hW.1 hW.2.2.1 hWzero) (hCont V hV.1 hV.2.2.1 hVzero)
    hWm hVm hWn hVn hD (Bridges.scalePositiveOnInterior X hXno q hq.le W hW a ha) e (fun n => (hG n).1) heL
  have hClock : ∀ᵐ ω ∂P,Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω)) := by
    apply Eventually.of_forall
    intro ω
    simpa only [T,Tn,zero_sub] using Bridges.outerBandClockLimit U 0 a e (fun n => (hG n).1.le)
      he.antitone heL ω
  have hCst : UniformOnCompacts P (fun _ => U) U := by
    intro T
    exact .of_forall fun ω ε hε => ⟨0,fun _ _ _ _ => by simpa using hε⟩
  exact Bridges.killedDensityLimitFromIntervals P U (fun _ => U) hU.2.1 (fun _ => hU.2.1) hCst
    (RefractedLevy2010.cor22 X hC δ hδ b x U hU) T Tn ((hMeas _).2.min (hMeas _).1)
    (fun n => (hMeas _).2.min (hMeas _).1) hClock q hq _ fn hDen hLim
    (fun _ _ => ⟨C,hCp,hB.mono fun _ H y _ => H y⟩)
