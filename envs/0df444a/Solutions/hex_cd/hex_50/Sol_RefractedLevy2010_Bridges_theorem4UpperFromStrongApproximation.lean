-- Prove2me | solution 1 for RefractedLevy2010.Bridges.theorem4UpperFromStrongApproximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:59:41.531864+00:00
-- url     : https://prove2.me/submissions/4f03a669-c512-4c5a-9722-4f70be745ca4

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_c8.hex_54.Thm_RefractedLevy2010_cor22
import Theorems.hex_b4.hex_62.Thm_RefractedLevy2010_Bridges_upperAtStableClocksFromStrongApproximation
import Theorems.hex_c2.hex_26.Thm_RefractedLevy2010_Bridges_genericTwoSidedClockLimits
import Theorems.hex_47.hex_b2.Thm_RefractedLevy2010_Bridges_genericOutwardBarrierSequence
import Theorems.hex_3a.hex_56.Thm_RefractedLevy2010_Bridges_outerBandClockLimit
import Theorems.hex_05.hex_6b.Thm_RefractedLevy2010_Bridges_refractedSpatialShift
import Theorems.hex_99.hex_f4.Thm_RefractedLevy2010_Bridges_refractedKernelTranslation
import Theorems.hex_04.hex_92.Thm_RefractedLevy2010_Bridges_strictClockOuterContinuity
import Theorems.hex_bf.hex_43.Thm_RefractedLevy2010_Bridges_distinctPassageNoFiniteTie
import Theorems.hex_3d.hex_86.Thm_RefractedLevy2010_Bridges_twoClockUpperPayoffLimit
import Theorems.hex_43.hex_e7.Thm_RefractedLevy2010_Bridges_refractedMovingKernelLimit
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
    exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} =
      w W V δ b x 0/w W V δ b a 0 := by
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
  let L (k : ℕ) := lower U (-e k)
  let A (k : ℕ) := upper U (a+e k)
  let R (k : ℕ) := w W V δ b x (-e k)/w W V δ b (a+e k) (-e k)
  have hEx (k : ℕ) : exitValue P q (A k) {ω | A k ω<L k ω} = R k := by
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
    have hCl : ∀ᵐ ω ∂P,Tendsto (fun n => lower (fun t ω => Un n t ω+e k) 0 ω) atTop
        (𝓝 (lower (fun t ω => U t ω+e k) 0 ω)) ∧
      Tendsto (fun n => upper (fun t ω => Un n t ω+e k) (a+2*e k) ω) atTop
        (𝓝 (upper (fun t ω => U t ω+e k) (a+2*e k) ω)) := by
      simp_rw [hSl,hSu,hSln,hSun]
      exact hGen (-e k) (by simpa only [zero_sub] using hGl) (a+e k) hGu
    have hs := Bridges.upperAtStableClocksFromStrongApproximation X hC δ (b+e k) (a+2*e k) (x+e k) q
      hδ hq hUBV (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      𝓕n hCn Xn hA (fun t ω => U t ω+e k) hU' (fun n t ω => Un n t ω+e k)
      (fun n => (hUn' n).1) W V hW hV hCl
    rw [hSl,hSu] at hs
    have H₁ := (Bridges.refractedKernelTranslation W V δ b x (-e k) (e k)).1
    have H₂ := (Bridges.refractedKernelTranslation W V δ b (a+e k) (-e k) (e k)).1
    rw [neg_add_cancel] at H₁ H₂
    rw [show a+e k+e k=a+2*e k by ring] at H₂
    rw [H₁,H₂] at hs
    exact hs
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
  have hA : Tendsto (fun n => a+e n) atTop (𝓝 a) := by
    simpa only [add_zero] using tendsto_const_nhds.add heL
  have hE : Tendsto (fun n => -e n) atTop (𝓝 0) := by simpa only [neg_zero] using heL.neg
  have hWl (F : ℕ → ℝ) (t : ℝ) (hf : Tendsto F atTop (𝓝 t)) :
      Tendsto (fun n => w W V δ b (F n) (-e n)) atTop (𝓝 (w W V δ b t 0)) :=
    Bridges.refractedMovingKernelLimit W V δ b t 0 F (fun n => -e n) hf hE hb
      (.of_forall fun n => (neg_nonpos.mpr (hG n).1.le).trans hb) (hCont W hW.1 hW.2.2.1 hWzero)
      (hCont V hV.1 hV.2.2.1 hVzero) hV.1 hVn hVm hD (fun _ => hWm.deriv_nonneg)
  have hWa := Bridges.scalePositiveOnInterior X hXno q hq.le W hW a ha
  have hwa : 0 < w W V δ b a 0 := by
    have hI : 0 ≤ ∫ z in b..a,V (a-z)*deriv W z :=
      intervalIntegral.integral_nonneg hba (fun z _ => mul_nonneg (hVn _) hWm.deriv_nonneg)
    simpa only [w,sub_zero] using hWa.trans_le (le_add_of_nonneg_right (mul_nonneg hδ.1.le hI))
  have hR : Tendsto R atTop (𝓝 (w W V δ b x 0/w W V δ b a 0)) :=
    (hWl (fun _ => x) x tendsto_const_nhds).div (hWl (fun n => a+e n) a hA) hwa.ne'
  have hLC : ∀ᵐ ω ∂P,Tendsto (fun n => L n ω) atTop (𝓝 (lower U 0 ω)) := by
    apply Eventually.of_forall
    intro ω
    obtain ⟨h₁,_,h₃,_⟩ := Bridges.strictClockOuterContinuity U ω 0 a e
      (fun n => (hG n).1.le) he.antitone heL
    have H := h₃ ▸ tendsto_atTop_iInf h₁
    simpa only [L,zero_sub] using H
  have hUC : ∀ᵐ ω ∂P,Tendsto (fun n => A n ω) atTop (𝓝 (upper U a ω)) := by
    apply Eventually.of_forall
    intro ω
    obtain ⟨_,h₂,_,h₄⟩ := Bridges.strictClockOuterContinuity U ω 0 a e
      (fun n => (hG n).1.le) he.antitone heL
    simpa only [A,h₄] using tendsto_atTop_iInf h₂
  have hTie : ∀ᵐ ω ∂P, upper U a ω=lower U 0 ω → upper U a ω=⊤ := by
    filter_upwards [hU.2.2] with ω hw h
    have hInit : U 0 ω=x := by simpa only [X.X_zero,NNReal.coe_zero,add_zero,
      intervalIntegral.integral_same,mul_zero,sub_zero] using hw 0
    exact Bridges.distinctPassageNoFiniteTie U ω (hU.2.1.2.1 ω) a 0
      (hInit.symm ▸ hx) (hInit.symm ▸ hxa) ha h.symm
  have hO := Bridges.twoClockUpperPayoffLimit P q hq (upper U a) (lower U 0) A L
    (hMeas a).1 (hMeas 0).2 (fun n => (hMeas (a+e n)).1) (fun n => (hMeas (-e n)).2)
    hUC hLC hTie
  simp_rw [hEx] at hO
  exact tendsto_nhds_unique hO hR
