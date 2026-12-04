-- Prove2me | solution 1 for Kyprianou.Ch07.spectralPotentialBoundedCompactIncrementsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:57:47.931875+00:00
-- url     : https://prove2.me/submissions/6d8e270a-9406-404b-9ab3-fe7e5a0793df

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

open Complex

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (g : ℝ → ℝ) (hg : Continuous g)
    (hIg : Integrable g) (hg0 : ∀ θ, 0 ≤ g θ)
    (ρ c q : ℝ) (hρ : 0 < ρ) (hc : 0 < c) (hq0 : 0 ≤ q) (hq : q < 1)
    (hNear : ∀ θ, |θ| < ρ → c*θ^2 ≤ 1-(charFun M θ).re)
    (hFar : ∀ θ, ρ ≤ |θ| → ‖charFun M θ‖ ≤ q)
    (hBR : Integrable (fun θ => g θ*((1-charFun M θ)⁻¹).re))
    (G : ℝ → ℝ → ℝ)
    (hG : ∀ r : ℝ, 1/2 ≤ r → r < 1 → ∀ x : ℝ, G r x =
      (∫ θ, Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ)*(1-(r:ℂ)*charFun M θ)⁻¹).re)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1/2 ≤ r → r < 1 → ∀ x h : ℝ, |h| ≤ K →
      |G r (x+h)-G r x| ≤ B := by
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


  have abelReciprocalNormLeBoundaryOfNonzeroV1 (z : ℂ) (r : ℝ) (htr : 1/2 ≤ r) (hr : r ≤ 1)
      (hz : 0 ≤ (1-z).re) (hne : z ≠ 1) : ‖(1-(r:ℂ)*z)⁻¹‖ ≤ 2 * ‖(1-z)⁻¹‖ := by
    let w := 1-z
    have hrp : 0 < r := by linarith
    have hkey : 1-(r:ℂ)*z = (↑(1-r):ℂ) + (r:ℂ)*w := by
      dsimp [w]
      push_cast
      ring
    have hh : r*‖w‖ ≤ ‖1-(r:ℂ)*z‖ := by
      suffices hsq : (r*‖w‖)^2 ≤ ‖1-(r:ℂ)*z‖^2 by
        simpa only [abs_of_nonneg (mul_nonneg hrp.le (norm_nonneg _)),abs_of_nonneg (norm_nonneg _)]
          using (sq_le_sq.mp hsq)
      rw [← Complex.normSq_eq_norm_sq, mul_pow, ← Complex.normSq_eq_norm_sq, hkey]
      rw [Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, zero_add]
      have hcross : 0 ≤ (1-r)*r*w.re := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) hrp.le) hz
      nlinarith [sq_nonneg (1-r)]
    have hw : w ≠ 0 := sub_ne_zero.mpr hne.symm
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [norm_inv, norm_inv]
    calc
      _ ≤ (r*‖w‖)⁻¹ := inv_anti₀ (mul_pos hrp hw0) hh
      _ = r⁻¹ * ‖w‖⁻¹ := mul_inv _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (norm_nonneg _))
        calc
          r⁻¹ ≤ (1/2:ℝ)⁻¹ := inv_anti₀ (by norm_num) htr
          _ = 2 := by norm_num

  have quadraticGapBoundsWeightedBoundaryReciprocalV1 (z : ℂ) (θ c : ℝ) (hc : 0 < c)
      (hgap : c * θ^2 ≤ (1-z).re) :
      |θ| * ‖(1-z)⁻¹‖ ≤ Real.sqrt (((1-z)⁻¹).re / c) := by
    let w := 1-z
    change |θ| * ‖w⁻¹‖ ≤ Real.sqrt ((w⁻¹).re/c)
    by_cases hw : w=0
    · simp [hw]
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hR : 0 ≤ (w⁻¹).re := by
      rw [Complex.inv_re]
      exact div_nonneg ((mul_nonneg hc.le (sq_nonneg θ)).trans hgap) (Complex.normSq_nonneg _)
    suffices hsq : (|θ| * ‖w⁻¹‖)^2 ≤ (Real.sqrt ((w⁻¹).re/c))^2 by
      simpa only [abs_of_nonneg (mul_nonneg (abs_nonneg θ) (norm_nonneg _)),abs_of_nonneg (Real.sqrt_nonneg _)]
        using (sq_le_sq.mp hsq)
    rw [Real.sq_sqrt (div_nonneg hR hc.le), Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [mul_pow, sq_abs, norm_inv, inv_pow]
    have hs : 0 < ‖w‖ ^ 2 := pow_pos hw0 _
    rw [← div_eq_mul_inv, div_div]
    exact (div_le_div_iff₀ hs (mul_pos hs hc)).mpr (by nlinarith [mul_le_mul_of_nonneg_right hgap hs.le])

  have quadraticGapControlsAbelComplexIncrementV1
      (z : ℂ) (r θ h c δ K : ℝ)
      (hr : 1/2 ≤ r) (hr1 : r ≤ 1) (hc : 0 < c) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
      (hθ : |θ| ≤ δ) (hh : |h| ≤ K) (hgap : c*θ^2 ≤ (1-z).re) :
      ‖(Complex.exp ((θ*h:ℝ)*Complex.I)-1)*(1-(r:ℂ)*z)⁻¹‖ ≤
        (2*K*Real.exp (δ*K))*(1+((1-z)⁻¹).re/c) := by
    let w := (θ*h:ℝ)*Complex.I
    have hR : 0 ≤ (((1-z)⁻¹).re/c) := by
      rw [Complex.inv_re]
      exact div_nonneg (div_nonneg ((mul_nonneg hc.le (sq_nonneg _)).trans hgap)
        (Complex.normSq_nonneg _)) hc.le
    by_cases hz : θ=0
    · subst θ
      simp only [zero_mul,Complex.ofReal_zero,Complex.exp_zero,sub_self,norm_zero]
      positivity
    have hne : z ≠ 1 := by
      intro he
      simp only [he,sub_self,Complex.zero_re] at hgap
      exact (not_le_of_gt (mul_pos hc (sq_pos_of_ne_zero hz))) hgap
    have hn : ‖w‖ = |θ| * |h| := by simp [w,norm_mul,Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have he : ‖Complex.exp w-1‖ ≤ |θ| *(K*Real.exp (δ*K)) := by
      have hpoly := Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
      simp only [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_one,hn] at hpoly
      apply hpoly.trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact mul_le_mul hh (Real.exp_le_exp.mpr (mul_le_mul hθ hh (abs_nonneg _) hδ))
        (Real.exp_nonneg _) hK
    have hb := quadraticGapBoundsWeightedBoundaryReciprocalV1 z θ c hc hgap
    have hRb : ‖(1-(r:ℂ)*z)⁻¹‖ ≤ 2*‖(1-z)⁻¹‖ :=
      abelReciprocalNormLeBoundaryOfNonzeroV1 z r hr hr1
        ((mul_nonneg hc.le (sq_nonneg _)).trans hgap) hne
    have hS : Real.sqrt (((1-z)⁻¹).re/c) ≤ 1+((1-z)⁻¹).re/c := by
      have hs := Real.sq_sqrt hR
      nlinarith [sq_nonneg (Real.sqrt (((1-z)⁻¹).re/c)-1)]
    change ‖(Complex.exp w-1)*(1-(r:ℂ)*z)⁻¹‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ (|θ| *(K*Real.exp (δ*K)))*(2*‖(1-z)⁻¹‖) :=
        mul_le_mul he hRb (norm_nonneg _) (by positivity)
      _ = (2*K*Real.exp (δ*K))*(|θ| *‖(1-z)⁻¹‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb.trans hS) (by positivity)

  let R (θ : ℝ) := ((1-charFun M θ)⁻¹).re
  let D₁ := 2*K*Real.exp (ρ*K)
  let D₂ := 2/(1-q)
  let D (θ : ℝ) := D₁*(g θ + g θ*R θ/c)+D₂*g θ
  have hR0 (θ : ℝ) : 0 ≤ R θ := by
    dsimp [R]; rw [Complex.inv_re,Complex.sub_re,Complex.one_re]
    exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm (charFun M θ)).trans (norm_charFun_le_one θ)))
      (Complex.normSq_nonneg _)
  have hD0 (θ : ℝ) : 0 ≤ D θ := by
    dsimp only [D,D₁,D₂]
    exact add_nonneg (mul_nonneg (by positivity)
      (add_nonneg (hg0 _) (div_nonneg (mul_nonneg (hg0 _) (hR0 _)) hc.le)))
      (mul_nonneg (by positivity) (hg0 _))
  have hDI : Integrable D := ((hIg.add (hBR.div_const c)).const_mul D₁).add (hIg.const_mul D₂)
  refine ⟨∫ θ, D θ,integral_nonneg hD0,?_⟩
  intro r hr hr' x h hh
  have hr0 : 0 ≤ r := by linarith
  let H (u θ : ℝ) := Complex.exp ((θ*u:ℝ)*Complex.I)*(g θ:ℂ)*
    (1-(r:ℂ)*charFun M θ)⁻¹
  have hH (u : ℝ) : Integrable (H u) := spatialFourierDiscountedReciprocalIntegrableV1 M g hg hIg r u hr0 hr'
  have hF (θ : ℝ) : ‖H (x+h) θ-H x θ‖ =
      g θ * ‖(Complex.exp ((θ*h:ℝ)*Complex.I)-1)*(1-(r:ℂ)*charFun M θ)⁻¹‖ := by
    have he : H (x+h) θ-H x θ =
        (g θ:ℂ)*Complex.exp ((θ*x:ℝ)*Complex.I)*
          ((Complex.exp ((θ*h:ℝ)*Complex.I)-1)*(1-(r:ℂ)*charFun M θ)⁻¹) := by
      dsimp only [H]
      rw [show ((θ*(x+h):ℝ):ℂ)*Complex.I =
        ((θ*x:ℝ):ℂ)*Complex.I+((θ*h:ℝ):ℂ)*Complex.I by push_cast; ring,Complex.exp_add]
      ring
    rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hg0 _)]
    simp [Complex.norm_exp]
  have hDom (θ : ℝ) : ‖H (x+h) θ-H x θ‖ ≤ D θ := by
    rw [hF]
    by_cases ht : |θ| < ρ
    · have he := quadraticGapControlsAbelComplexIncrementV1 (charFun M θ) r θ h c ρ K
        hr hr'.le hc hρ.le hK ht.le hh (by simpa only [Complex.sub_re,Complex.one_re] using hNear θ ht)
      calc
        _ ≤ g θ*(D₁*(1+R θ/c)) := mul_le_mul_of_nonneg_left he (hg0 _)
        _ = D₁*(g θ+g θ*R θ/c) := by ring
        _ ≤ D θ := le_add_of_nonneg_right (mul_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr hq.le)) (hg0 _))
    · have hn := hFar θ (le_of_not_gt ht)
      have hrq : r*q ≤ q := mul_le_of_le_one_left hq0 hr'.le
      have hInv := (inverseDiscountedCharacteristicNormBoundV1 (charFun M θ) r q hr0 hn
        (hrq.trans_lt hq)).trans (inv_anti₀ (sub_pos.mpr hq) (sub_le_sub_left hrq 1))
      have hExp := norm_sub_le (Complex.exp ((θ*h:ℝ)*Complex.I)) 1
      simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_self,Real.exp_zero,norm_one] at hExp
      calc
        _ ≤ g θ*(2*(1-q)⁻¹) := mul_le_mul_of_nonneg_left
          (by rw [norm_mul]; exact mul_le_mul (hExp.trans_eq (by norm_num)) hInv (norm_nonneg _) (by norm_num))
          (hg0 _)
        _ = D₂*g θ := by dsimp [D₂]; ring
        _ ≤ D θ := le_add_of_nonneg_left (by
          exact mul_nonneg (by dsimp [D₁]; positivity)
            (add_nonneg (hg0 _) (div_nonneg (mul_nonneg (hg0 _) (hR0 _)) hc.le)))
  rw [hG r hr hr' (x+h),hG r hr hr' x,← Complex.sub_re]
  change |((∫ θ, H (x+h) θ)-(∫ θ, H x θ)).re| ≤ _
  rw [← integral_sub (hH (x+h)) (hH x)]
  calc
    _ ≤ ‖∫ θ, H (x+h) θ-H x θ‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ θ, ‖H (x+h) θ-H x θ‖ := norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono ((hH (x+h)).sub (hH x)).norm hDI hDom

