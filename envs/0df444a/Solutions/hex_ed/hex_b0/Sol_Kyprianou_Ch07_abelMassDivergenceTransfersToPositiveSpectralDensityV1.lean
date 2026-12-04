-- Prove2me | solution 1 for Kyprianou.Ch07.abelMassDivergenceTransfersToPositiveSpectralDensityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:16:12.138448+00:00
-- url     : https://prove2.me/submissions/f1ac0c62-4098-441f-a37d-ac284ce041d5

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (g : ℝ → ℝ) (hg : Continuous g)
    (hgI : Integrable g) (hg0 : ∀ θ, 0 ≤ g θ) (hgP : 0 < g 0)
    (hGap : ∀ ρ : ℝ, 0 < ρ → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ θ : ℝ, ρ ≤ |θ| → ‖charFun M θ‖ ≤ q)
    (δ : ℝ) (hδ : 0 < δ) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n ∧ r n < 1)
    (hDiv : Tendsto (fun n => ∫ θ in Icc (-δ) δ,
      (δ-|θ|)*((1-(r n:ℂ)*charFun M θ)⁻¹).re) atTop atTop) :
    Tendsto (fun n => ∫ θ, g θ*((1-(r n:ℂ)*charFun M θ)⁻¹).re) atTop atTop := by
  have inverseDiscountedCharacteristicNormBoundV1 (z : ℂ) (r q : ℝ)
      (hr : 0 ≤ r) (hq : ‖z‖ ≤ q) (hq' : r*q < 1) :
      ‖(1-(r:ℂ)*z)⁻¹‖ ≤ (1-r*q)⁻¹ := by
    have h : (1-r*q) ≤ (1-(r:ℂ)*z).re := by
      simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      have hz := mul_le_mul_of_nonneg_left ((Complex.re_le_norm z).trans hq) hr
      linarith
    rw [norm_inv]
    exact inv_anti₀ (sub_pos.mpr hq') (h.trans (Complex.re_le_norm _))

  have spatialFourierDiscountedReciprocalIntegrableV1
      (M : Measure ℝ) [IsProbabilityMeasure M] (g : ℝ → ℝ) (hg : Continuous g) (hIg : Integrable g)
      (r x : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
      Integrable (fun θ : ℝ => Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ)*
        (1-(r:ℂ)*charFun M θ)⁻¹) := by
    refine (hIg.norm.const_mul (1-r)⁻¹).mono' ?_ ?_
    · have hG : Measurable (fun θ : ℝ => (1-(r:ℂ)*charFun M θ)⁻¹) :=
        (measurable_const.sub (measurable_const.mul measurable_charFun)).inv
      exact (((by fun_prop : Measurable (fun θ : ℝ => Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ)))).mul hG).aestronglyMeasurable
    exact Eventually.of_forall fun θ => by
      rw [norm_mul,norm_mul,Complex.norm_real]
      have hp : ‖Complex.exp ((θ*x:ℝ)*Complex.I)‖=1 := by simp [Complex.norm_exp]
      rw [hp,one_mul,mul_comm ((1-r)⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (inverseDiscountedCharacteristicNormBoundV1 (charFun M θ) r 1 hr0 (norm_charFun_le_one _)
        (by simpa only [mul_one] using hr)).trans_eq (by simp)

  let b := g 0/2
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨ρ,hρ,hρg⟩ := Metric.continuousAt_iff.mp hg.continuousAt b hb
  have hG (θ : ℝ) (ht : |θ| < ρ) : b ≤ g θ := by
    have hh := hρg (show dist θ 0 < ρ by simpa [Real.dist_eq] using ht)
    rw [Real.dist_eq] at hh
    have he := (abs_lt.mp hh).1
    dsimp [b] at he ⊢
    linarith
  obtain ⟨q,hq0,hq,hFar⟩ := hGap ρ hρ
  let A := δ/b
  let B := δ/(1-q)
  have hA : 0 < A := div_pos hδ hb
  have hB : 0 ≤ B := div_nonneg hδ.le (sub_nonneg.mpr hq.le)
  let R (n : ℕ) (θ : ℝ) := ((1-(r n:ℂ)*charFun M θ)⁻¹).re
  have hR' (n : ℕ) (θ : ℝ) : 1-r n ≤ (1-(r n:ℂ)*charFun M θ).re := by
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hp := mul_le_mul_of_nonneg_left ((Complex.re_le_norm (charFun M θ)).trans (norm_charFun_le_one _)) (hr n).1
    linarith
  have hR0 (n : ℕ) (θ : ℝ) : 0 ≤ R n θ := by
    dsimp only [R]; rw [Complex.inv_re]
    exact div_nonneg ((sub_nonneg.mpr (hr n).2.le).trans (hR' n θ)) (Complex.normSq_nonneg _)
  have hRI (n : ℕ) : Integrable (fun θ => g θ*R n θ) := by
    have h : Integrable (fun θ : ℝ =>
        (Complex.exp ((θ*0:ℝ)*Complex.I)*(g θ:ℂ)*(1-(r n:ℂ)*charFun M θ)⁻¹).re) :=
      (spatialFourierDiscountedReciprocalIntegrableV1 M g hg hgI (r n) 0 (hr n).1 (hr n).2).re
    simpa only [mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,R] using h
  have hT (n : ℕ) :
      (∫ θ in Icc (-δ) δ, (δ-|θ|)*R n θ) ≤ A*(∫ θ, g θ*R n θ)+2*δ*B := by
    have hRc : Continuous (R n) := by
      apply Complex.continuous_re.comp
      apply (continuous_const.sub (continuous_const.mul continuous_charFun)).inv₀
      intro θ he
      change (1:ℂ)-(r n:ℂ)*charFun M θ = 0 at he
      have hh := hR' n θ
      rw [he,Complex.zero_re] at hh
      linarith [(hr n).2]
    have hRT : IntegrableOn (fun θ => (δ-|θ|)*R n θ) (Icc (-δ) δ) volume :=
      ((continuous_const.sub continuous_abs).mul hRc).continuousOn.integrableOn_compact isCompact_Icc
    have hBI : IntegrableOn (fun _ : ℝ => B) (Icc (-δ) δ) volume :=
      continuous_const.continuousOn.integrableOn_compact isCompact_Icc
    have hComp : (∫ θ in Icc (-δ) δ, (δ-|θ|)*R n θ) ≤
        ∫ θ in Icc (-δ) δ, A*(g θ*R n θ)+B := by
      apply setIntegral_mono_on hRT (((hRI n).const_mul A).integrableOn.add hBI) measurableSet_Icc
      intro θ hθ
      by_cases h : |θ| < ρ
      · have he : δ ≤ A*g θ := (by 
          have hh := mul_le_mul_of_nonneg_left (hG θ h) hA.le
          dsimp [A] at hh
          rwa [div_mul_cancel₀ _ hb.ne'] at hh)
        calc
          _ ≤ (A*g θ)*R n θ := mul_le_mul_of_nonneg_right ((sub_le_self δ (abs_nonneg _)).trans he) (hR0 _ _)
          _ = A*(g θ*R n θ) := by ring
          _ ≤ _ := le_add_of_nonneg_right hB
      · have hq' : r n*q ≤ q := mul_le_of_le_one_left hq0 (hr n).2.le
        have hInv := (inverseDiscountedCharacteristicNormBoundV1 (charFun M θ) (r n) q (hr n).1
          (hFar θ (le_of_not_gt h)) (hq'.trans_lt hq)).trans (inv_anti₀ (sub_pos.mpr hq)
            (sub_le_sub_left hq' 1))
        have he : R n θ ≤ (1-q)⁻¹ := (Complex.re_le_norm _).trans hInv
        calc
          _ ≤ δ*(1-q)⁻¹ := mul_le_mul (sub_le_self _ (abs_nonneg _)) he (hR0 _ _) hδ.le
          _ = B := by dsimp [B]; ring
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hA.le (mul_nonneg (hg0 _) (hR0 _ _)))
    rw [integral_add ((hRI n).const_mul A).integrableOn hBI,integral_const_mul,setIntegral_const,
      smul_eq_mul,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0 ≤ δ - -δ)] at hComp
    have hcut : (∫ θ in Icc (-δ) δ, g θ*R n θ) ≤ ∫ θ, g θ*R n θ :=
      setIntegral_le_integral (hRI n) (Eventually.of_forall fun θ => mul_nonneg (hg0 _) (hR0 n _))
    have hh := mul_le_mul_of_nonneg_left hcut hA.le
    linarith only [hComp,hh,show (δ - -δ)*B=2*δ*B by ring]
  refine tendsto_atTop.2 fun C => ?_
  filter_upwards [tendsto_atTop.1 hDiv (A*C+2*δ*B)] with n h
  have he := hT n
  change A*C+2*δ*B ≤ ∫ θ in Icc (-δ) δ, (δ-|θ|)*R n θ at h
  change C ≤ ∫ θ, g θ*R n θ
  apply le_of_mul_le_mul_left _ hA
  linarith only [h,he]

