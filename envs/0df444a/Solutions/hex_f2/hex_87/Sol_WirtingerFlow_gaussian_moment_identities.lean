-- Prove2me | solution 1 for WirtingerFlow.gaussian_moment_identities
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:57:28.828155+00:00
-- url     : https://prove2.me/submissions/23305e10-2693-4135-a295-d328d2ff3291

import Mathlib
import Definitions.hex_b4.hex_cd.Def_WirtingerFlow_Basic

open MeasureTheory ProbabilityTheory Complex Matrix

namespace WirtingerFlow

theorem _root_.solution {n : ℕ} (u v : Sig n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ a, ((inner ℂ u (toSig a) * inner ℂ (toSig a) v).re) ^ 2 ∂(cnGauss n) =
      1 / 2 + 3 / 2 * (inner ℂ u v).re ^ 2 - 1 / 2 * (inner ℂ u v).im ^ 2 ∧
    ∫ a, (inner ℂ u (toSig a) * inner ℂ (toSig a) v).re * ‖inner ℂ (toSig a) v‖ ^ 2 ∂(cnGauss n) =
      2 * (inner ℂ u v).re ∧
    ∀ k : ℕ, ∫ a, ‖inner ℂ (toSig a) v‖ ^ (2 * k) ∂(cnGauss n) = (k.factorial : ℝ) := by
  have hm : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
  letI : IsProbabilityMeasure stdCGauss := Measure.isProbabilityMeasure_map hm.aemeasurable
  letI : IsProbabilityMeasure (cnGauss n) := by unfold cnGauss; infer_instance
  have radial (k : ℕ) : ∫ t : ℝ in Set.Ioi 0, Real.exp (-t) * t ^ k = (k.factorial : ℝ) := by
    have hg := Real.Gamma_eq_integral (show 0 < (k : ℝ) + 1 by positivity)
    simpa [Real.Gamma_nat_eq_factorial, Real.rpow_natCast] using hg.symm
  have planeMoment (k : ℕ) : (∫ z : ℂ, ‖z‖ ^ (2*k) * Real.exp (-‖z‖ ^ 2)) =
      Real.pi * (k.factorial : ℝ) := by
    have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((2*k : ℕ) : ℝ))
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (2*k)])
    rw [show ((((2*k : ℕ) : ℝ) + 2) / 2) = (k : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial] at h
    simp only [Real.rpow_natCast, Real.rpow_two] at h
    simpa using h
  let q : NNReal := 1/2
  have pdf (x : ℝ) : gaussianPDFReal 0 q x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x^2) := by
    norm_num [q, gaussianPDFReal, mul_assoc]
    field_simp
  have scalarMoment (k : ℕ) : (∫ z : ℂ, ‖z‖ ^ (2*k) ∂stdCGauss) = (k.factorial : ℝ) := by
    let f := fun z : ℂ => Real.pi⁻¹ * (‖z‖^(2*k) * Real.exp (-‖z‖^2))
    have hf : (∫ z, f z) = (k.factorial : ℝ) := by
      dsimp [f]
      rw [integral_const_mul, planeMoment, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
    rw [← hf, ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    unfold stdCGauss
    rw [integral_map hm.aemeasurable (by fun_prop),
      gaussianReal_of_var_ne_zero 0 (show q ≠ 0 by norm_num [q]),
      prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top),
      ← Measure.volume_eq_prod]
    apply integral_congr_ae
    filter_upwards with p
    have ez : (p.1 : ℂ) + (p.2 : ℂ) * I = Complex.measurableEquivRealProd.symm p := by
      apply Complex.ext <;> simp
    have en : ‖Complex.measurableEquivRealProd.symm p‖^2 = p.1^2+p.2^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [pow_two]
    simp only [ENNReal.toReal_mul, toReal_gaussianPDF, pdf, smul_eq_mul, ez, f, en]
    rw [neg_add, Real.exp_add]
    have hs := Real.sq_sqrt Real.pi_pos.le
    field_simp [Real.pi_ne_zero, ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)] <;> rw [hs] <;> ring
  let psi := fun (b z : ℂ) => Complex.exp (((b * (starRingEnd ℂ) z).re : ℂ) * I)
  have fourier (b : ℂ) : (∫ z, psi b z ∂stdCGauss) = Complex.exp (-((‖b‖^2 : ℝ) : ℂ)/4) := by
    unfold stdCGauss
    rw [integral_map hm.aemeasurable (by dsimp [psi]; fun_prop)]
    have split (p : ℝ × ℝ) : psi b ((p.1 : ℂ) + (p.2 : ℂ)*I) =
        Complex.exp ((b.re : ℂ) * p.1 * I) * Complex.exp ((b.im : ℂ) * p.2 * I) := by
      rw [← Complex.exp_add]
      congr 1
      simp [psi, Complex.mul_re, Complex.mul_im, add_mul]
    simp_rw [split]
    rw [integral_prod_mul (fun x : ℝ => Complex.exp ((b.re : ℂ)*x*I)) (fun x : ℝ => Complex.exp ((b.im : ℂ)*x*I)), ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal,
      charFun_gaussianReal, ← Complex.exp_add, Complex.sq_norm, Complex.normSq_apply]
    congr 1
    push_cast
    ring
  have projMeas (w : Sig n) : Measurable (fun a : Fin n → ℂ => inner ℂ (toSig a) w) := by
    change Measurable (fun a : Fin n → ℂ => ∑ i, w i * (starRingEnd ℂ) (a i))
    fun_prop
  have projLaw (w : Sig n) (hw : ‖w‖ = 1) :
      (cnGauss n).map (fun a => inner ℂ (toSig a) w) = stdCGauss := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, integral_map (projMeas w).aemeasurable (by fun_prop), charFun_apply]
    have phase (z : ℂ) : Complex.exp ((inner ℝ z t : ℝ) * I) = psi t z := rfl
    simp_rw [phase]
    have factor (a : Fin n → ℂ) : psi t (inner ℂ (toSig a) w) =
        ∏ i, psi (w i * (starRingEnd ℂ) t) (a i) := by
      change Complex.exp (((t * (starRingEnd ℂ) (∑ i, w i * (starRingEnd ℂ) (a i))).re : ℂ)*I) = _
      rw [← Complex.conj_re (t * _)]
      simp only [map_mul, Complex.conj_conj, Finset.mul_sum, Complex.re_sum,
        Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      apply Finset.prod_congr rfl
      intro i _
      simp [psi, mul_left_comm, mul_assoc, mul_comm]
      congr 1 <;> ring
    simp_rw [factor]
    unfold cnGauss
    rw [integral_fintype_prod_eq_prod]
    simp_rw [fourier, ← Complex.exp_sum, norm_mul, Complex.norm_conj, mul_pow, Complex.ofReal_mul]
    congr 1
    simp_rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
      ← EuclideanSpace.norm_sq_eq, hw]
    norm_num
  have moments (w : Sig n) (hw : ‖w‖ = 1) (k : ℕ) :
      (∫ a, ‖inner ℂ (toSig a) w‖^(2*k) ∂cnGauss n) = (k.factorial : ℝ) := by
    rw [← scalarMoment k, ← projLaw w hw, integral_map (projMeas w).aemeasurable (by fun_prop)]
  let Q := fun (w : Sig n) (a : Fin n → ℂ) => ‖inner ℂ (toSig a) w‖^4
  have fourth (w : Sig n) : (∫ a, Q w a ∂cnGauss n) = 2*‖w‖^4 := by
    by_cases h : w = 0
    · simp [Q,h]
    have h' := moments _ (norm_smul_inv_norm (𝕜 := ℂ) h) 2
    norm_num [inner_smul_right, norm_mul, mul_pow, integral_const_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← Complex.ofReal_inv] at h'
    change (∫ a, ‖inner ℂ (toSig a) w‖^4 ∂cnGauss n) = _
    field_simp [norm_ne_zero_iff.mpr h] at h'
    linarith
  have iq (w : Sig n) : Integrable (Q w) (cnGauss n) := by
    by_cases h : w = 0
    · simp [Q,h]
    apply Integrable.of_integral_ne_zero
    rw [fourth]
    positivity
  let W := fun c : ℂ => u + c • v
  have wnorm (c : ℂ) : ‖W c‖^4 = (1 + 2*(c * inner ℂ u v).re + ‖c‖^2)^2 := by
    dsimp only [W]
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, norm_add_sq (𝕜 := ℂ), inner_smul_right,
      norm_smul, hu, hv]
    simp
  have point (c : ℂ) (a : Fin n → ℂ) :
      Q (W c) a = ‖inner ℂ (toSig a) u + c * inner ℂ (toSig a) v‖^4 := by
    simp [Q,W,inner_add_right,inner_smul_right]
  have conjU (a : Fin n → ℂ) : inner ℂ u (toSig a) = (starRingEnd ℂ) (inner ℂ (toSig a) u) :=
    (inner_conj_symm _ _).symm
  refine ⟨?_, ?_, moments v hv⟩
  · have pol (a : Fin n → ℂ) : (inner ℂ u (toSig a) * inner ℂ (toSig a) v).re ^ 2 =
        (3 * (Q (W (1)) a + Q (W (-1)) a) - (Q (W (I)) a + Q (W (-I)) a) - 4 * (Q u a + Q v a)) / 32 := by
      simp only [point]
      simp only [Q, conjU, show (4:ℕ) = 2*2 by decide, pow_mul, Complex.sq_norm,
        Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      norm_num <;> ring
    simp_rw [pol]
    rw [integral_div]
    have hr := (iq (W 1)).add (iq (W (-1)))
    have hi := (iq (W I)).add (iq (W (-I)))
    erw [integral_sub ((hr.const_mul 3).sub hi) (((iq u).add (iq v)).const_mul 4),
      integral_sub (hr.const_mul 3) hi, integral_const_mul, integral_const_mul,
      integral_add (iq (W 1)) (iq (W (-1))), integral_add (iq (W I)) (iq (W (-I))),
      integral_add (iq u) (iq v)]
    simp only [fourth, wnorm, hu, hv]
    norm_num [Complex.mul_re] <;> ring
  · have pol (a : Fin n → ℂ) : (inner ℂ u (toSig a) * inner ℂ (toSig a) v).re * ‖inner ℂ (toSig a) v‖^2 =
        ((Q (W (2)) a - Q (W (-2)) a) - 2 * (Q (W (1)) a - Q (W (-1)) a)) / 48 := by
      simp only [point]
      simp only [Q, conjU, show (4:ℕ) = 2*2 by decide, pow_mul, Complex.sq_norm,
        Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      norm_num <;> ring
    simp_rw [pol]
    rw [integral_div]
    erw [integral_sub ((iq (W 2)).sub (iq (W (-2)))) (((iq (W 1)).sub (iq (W (-1)))).const_mul 2),
      integral_const_mul, integral_sub (iq (W 2)) (iq (W (-2))), integral_sub (iq (W 1)) (iq (W (-1)))]
    simp only [fourth, wnorm, hu, hv]
    norm_num [Complex.mul_re] <;> ring

end WirtingerFlow
