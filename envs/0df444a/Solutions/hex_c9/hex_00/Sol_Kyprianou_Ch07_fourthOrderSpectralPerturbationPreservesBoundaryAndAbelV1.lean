-- Prove2me | solution 1 for Kyprianou.Ch07.fourthOrderSpectralPerturbationPreservesBoundaryAndAbelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:22:54.381214+00:00
-- url     : https://prove2.me/submissions/0abbe902-9f36-4fdb-9038-d01a058665d8

import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
open MeasureTheory Filter Set
set_option autoImplicit false

theorem solution
    (z w : ℝ → ℂ) (hz : Continuous z) (hw : Continuous w)
    (hz1 : ∀ θ, ‖z θ‖ ≤ 1) (hw1 : ∀ θ, ‖w θ‖ ≤ 1) (h0 : z 0 = w 0)
    (δ c d C : ℝ) (hδ : 0 < δ) (hc : 0 < c) (hd : 0 < d) (hC : 0 ≤ C)
    (hgap : ∀ θ ∈ Icc (-δ) δ, c*θ^2 ≤ (1-z θ).re ∧ d*θ^2 ≤ (1-w θ).re)
    (hClose : ∀ θ ∈ Icc (-δ) δ, ‖z θ-w θ‖ ≤ C*θ^4)
    (r : ℕ → ℝ) (hr : ∀ n, 1/2 ≤ r n ∧ r n < 1) :
    (IntegrableOn (fun θ => ((1-z θ)⁻¹).re) (Ioo (-δ) δ) volume ↔
      IntegrableOn (fun θ => ((1-w θ)⁻¹).re) (Ioo (-δ) δ) volume) ∧
    (Tendsto (fun n => ∫ θ in Icc (-δ) δ, (δ-|θ|)*((1-(r n:ℂ)*z θ)⁻¹).re)
      atTop atTop →
    Tendsto (fun n => ∫ θ in Icc (-δ) δ, (δ-|θ|)*((1-(r n:ℂ)*w θ)⁻¹).re)
      atTop atTop) := by
  have fourthOrderPerturbationBoundsAbelResolventDifferenceV1
      (z w : ℂ) (θ r c d C : ℝ) (hc : 0 < c) (hd : 0 < d) (hC : 0 ≤ C)
      (hr : 1/2 ≤ r) (hr1 : r ≤ 1) (hθ : θ ≠ 0)
      (hz : c*θ^2 ≤ (1-z).re) (hw : d*θ^2 ≤ (1-w).re)
      (hClose : ‖z-w‖ ≤ C*θ^4) :
      ‖(1-(r:ℂ)*z)⁻¹-(1-(r:ℂ)*w)⁻¹‖ ≤ 4*C/(c*d) := by
    let A := 1-(r:ℂ)*z
    let B := 1-(r:ℂ)*w
    have hrp : 0 < r := by linarith
    have hsq : 0 < θ^2 := sq_pos_of_ne_zero hθ
    have hf (u : ℂ) (a : ℝ) (ha : 0 < a) (hu : a*θ^2 ≤ (1-u).re) :
        a*θ^2/2 ≤ ‖1-(r:ℂ)*u‖ := by
      apply le_trans _ (Complex.re_le_norm _)
      rw [Complex.sub_re,Complex.one_re] at hu
      simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      have h1 := mul_le_mul_of_nonneg_left hu hrp.le
      have h2 := mul_le_mul_of_nonneg_right hr (mul_nonneg ha.le hsq.le)
      linarith
    have hA : c*θ^2/2 ≤ ‖A‖ := hf z c hc hz
    have hB : d*θ^2/2 ≤ ‖B‖ := hf w d hd hw
    have hApos : 0 < ‖A‖ := lt_of_lt_of_le (by positivity) hA
    have hBpos : 0 < ‖B‖ := lt_of_lt_of_le (by positivity) hB
    have hneA : A ≠ 0 := norm_pos_iff.mp hApos
    have hneB : B ≠ 0 := norm_pos_iff.mp hBpos
    have he : A⁻¹-B⁻¹ = (r:ℂ)*(z-w)/(A*B) := by
      have hnum : B-A = (r:ℂ)*(z-w) := by dsimp [A,B]; ring
      rw [← hnum]
      field_simp [hneA,hneB]
    have hnum : ‖(r:ℂ)*(z-w)‖ ≤ C*θ^4 := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hrp.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans hClose
    change ‖A⁻¹-B⁻¹‖ ≤ _
    rw [he,norm_div,norm_mul A B]
    calc
      _ ≤ (C*θ^4)/(‖A‖*‖B‖) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (C*θ^4)/((c*θ^2/2)*(d*θ^2/2)) := div_le_div_of_nonneg_left
        (mul_nonneg hC (by positivity)) (by positivity)
        (mul_le_mul hA hB (by positivity) (norm_nonneg _))
      _ = _ := by field_simp [hc.ne',hd.ne',hθ]; ring
  have boundaryIntegrabilityStableUnderFourthOrderV1
      (z w : ℝ → ℂ) (hz : Measurable z) (hw : Measurable w)
      (δ c d C : ℝ) (hc : 0 < c) (hd : 0 < d) (hC : 0 ≤ C)
      (hgap : ∀ θ ∈ Ioo (-δ) δ, c*θ^2 ≤ (1-z θ).re ∧ d*θ^2 ≤ (1-w θ).re)
      (hClose : ∀ θ ∈ Ioo (-δ) δ, ‖z θ-w θ‖ ≤ C*θ^4) :
      IntegrableOn (fun θ => ((1-z θ)⁻¹).re) (Ioo (-δ) δ) volume ↔
        IntegrableOn (fun θ => ((1-w θ)⁻¹).re) (Ioo (-δ) δ) volume := by
    let S := Ioo (-δ) δ
    let μ := (volume : Measure ℝ).restrict S
    let R (u : ℝ → ℂ) (θ : ℝ) := ((1-u θ)⁻¹).re
    let B := 4*C/(c*d)
    have hB : Integrable (fun _ : ℝ => B) μ := integrableOn_const (by simp [S,Real.volume_Ioo])
    have hM (u : ℝ → ℂ) (hu : Measurable u) : Measurable (R u) :=
      Complex.continuous_re.measurable.comp ((measurable_const.sub hu).inv)
    have hZ : ∀ᵐ θ ∂μ, θ ≠ 0 := ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hS : ∀ᵐ θ ∂μ, θ ∈ S := ae_restrict_mem measurableSet_Ioo
    have hD : ∀ᵐ θ ∂μ, ‖R z θ-R w θ‖ ≤ B := by
      filter_upwards [hZ,hS] with θ hθ hs
      have h := fourthOrderPerturbationBoundsAbelResolventDifferenceV1 (z θ) (w θ) θ 1 c d C
        hc hd hC (by norm_num) le_rfl hθ (hgap θ hs).1 (hgap θ hs).2 (hClose θ hs)
      apply le_trans _ (by simpa only [Complex.ofReal_one,one_mul] using h)
      change |((1-z θ)⁻¹).re-((1-w θ)⁻¹).re| ≤ _
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have hI : Integrable (fun θ => R z θ-R w θ) μ :=
      hB.mono' ((hM z hz).sub (hM w hw)).aestronglyMeasurable hD
    change Integrable (R z) μ ↔ Integrable (R w) μ
    constructor
    · intro h
      exact (h.sub hI).congr (Eventually.of_forall fun x => by dsimp only [Pi.sub_apply,Pi.add_apply]; ring)
    · intro h
      exact (h.add hI).congr (Eventually.of_forall fun x => by dsimp only [Pi.sub_apply,Pi.add_apply]; ring)
  have tentAbelDivergenceStableUnderFourthOrderV1
      (z w : ℝ → ℂ) (hz : Continuous z) (hw : Continuous w)
      (hz1 : ∀ θ, ‖z θ‖ ≤ 1) (hw1 : ∀ θ, ‖w θ‖ ≤ 1)
      (h0 : z 0 = w 0)
      (δ c d C : ℝ) (hδ : 0 < δ) (hc : 0 < c) (hd : 0 < d) (hC : 0 ≤ C)
      (hgap : ∀ θ ∈ Icc (-δ) δ, c*θ^2 ≤ (1-z θ).re ∧ d*θ^2 ≤ (1-w θ).re)
      (hClose : ∀ θ ∈ Icc (-δ) δ, ‖z θ-w θ‖ ≤ C*θ^4)
      (r : ℕ → ℝ) (hr : ∀ n, 1/2 ≤ r n ∧ r n < 1)
      (hdiv : Tendsto (fun n => ∫ θ in Icc (-δ) δ, (δ-|θ|)*((1-(r n:ℂ)*z θ)⁻¹).re)
        atTop atTop) :
      Tendsto (fun n => ∫ θ in Icc (-δ) δ, (δ-|θ|)*((1-(r n:ℂ)*w θ)⁻¹).re)
        atTop atTop := by
    let B := 4*C/(c*d)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    let F (u : ℝ → ℂ) (n : ℕ) (θ : ℝ) := (δ-|θ|)*((1-(r n:ℂ)*u θ)⁻¹).re
    have hCont (u : ℝ → ℂ) (hu : Continuous u) (hu1 : ∀ θ, ‖u θ‖ ≤ 1) (n : ℕ) :
        Continuous (F u n) := by
      have hr0 : 0 ≤ r n := by linarith [(hr n).1]
      apply (continuous_const.sub continuous_abs).mul
      apply Complex.continuous_re.comp
      apply (continuous_const.sub (continuous_const.mul hu)).inv₀
      intro θ he
      change (1:ℂ)-(r n:ℂ)*u θ=0 at he
      have hz := congrArg Complex.re he
      simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,Complex.zero_re] at hz
      have hh := mul_le_mul_of_nonneg_left ((Complex.re_le_norm (u θ)).trans (hu1 θ)) hr0
      linarith [(hr n).2]
    have hDiff (n : ℕ) : (∫ θ in Icc (-δ) δ, F z n θ) ≤
        (∫ θ in Icc (-δ) δ, F w n θ) + 2*δ*(δ*B) := by
      have hI (u : ℝ → ℂ) (hu : Continuous u) (hu1 : ∀ θ, ‖u θ‖ ≤ 1) :
          IntegrableOn (F u n) (Icc (-δ) δ) volume :=
        (hCont u hu hu1 n).continuousOn.integrableOn_compact isCompact_Icc
      have hCst : IntegrableOn (fun _ : ℝ => δ*B) (Icc (-δ) δ) volume :=
        continuous_const.continuousOn.integrableOn_compact isCompact_Icc
      have hle : (∫ θ in Icc (-δ) δ, F z n θ) ≤ ∫ θ in Icc (-δ) δ, F w n θ+δ*B := by
        apply setIntegral_mono_on (hI z hz hz1) ((hI w hw hw1).add hCst) measurableSet_Icc
        intro θ hθ
        have hWt : 0 ≤ δ-|θ| := sub_nonneg.mpr (abs_le.mpr hθ)
        by_cases h : θ=0
        · subst θ
          dsimp only [F]
          rw [h0]
          exact le_add_of_nonneg_right (mul_nonneg hδ.le hB)
        have hb := fourthOrderPerturbationBoundsAbelResolventDifferenceV1 (z θ) (w θ) θ (r n) c d C
          hc hd hC (hr n).1 (hr n).2.le h (hgap θ hθ).1 (hgap θ hθ).2 (hClose θ hθ)
        have he := (Complex.re_le_norm ((1-(r n:ℂ)*z θ)⁻¹-(1-(r n:ℂ)*w θ)⁻¹)).trans hb
        rw [Complex.sub_re] at he
        have hm := mul_le_mul_of_nonneg_left he hWt
        have hh := mul_le_mul_of_nonneg_right (sub_le_self δ (abs_nonneg θ)) hB
        dsimp only [F,Pi.add_apply]
        dsimp only [B] at hh ⊢
        linarith only [hm,hh]
      rw [integral_add (hI w hw hw1) hCst,setIntegral_const,smul_eq_mul,Measure.real,
        Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0 ≤ δ - -δ)] at hle
      linarith only [hle,show (δ - -δ)*(δ*B)=2*δ*(δ*B) by ring]
    refine tendsto_atTop.2 fun L => ?_
    filter_upwards [tendsto_atTop.1 hdiv (L+2*δ*(δ*B))] with n hn
    have he := hDiff n
    change L+2*δ*(δ*B) ≤ ∫ θ in Icc (-δ) δ, F z n θ at hn
    change L ≤ ∫ θ in Icc (-δ) δ, F w n θ
    linarith
  exact ⟨boundaryIntegrabilityStableUnderFourthOrderV1 z w hz.measurable hw.measurable δ c d C hc hd hC
    (fun θ hθ => hgap θ (Ioo_subset_Icc_self hθ)) (fun θ hθ => hClose θ (Ioo_subset_Icc_self hθ)),
    tentAbelDivergenceStableUnderFourthOrderV1 z w hz hw hz1 hw1 h0 δ c d C hδ hc hd hC hgap hClose r hr⟩
