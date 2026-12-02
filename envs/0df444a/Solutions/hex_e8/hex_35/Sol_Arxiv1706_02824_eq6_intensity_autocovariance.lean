-- Prove2me | solution 1 for Arxiv1706_02824.eq6_intensity_autocovariance
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T16:32:21.139908+00:00
-- url     : https://prove2.me/submissions/0ff5d87c-c2b1-4338-892e-43cfd7571b49

import Mathlib
import Definitions.hex_d6.hex_df.Def_Arxiv1706_02824_Basic

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ComplexConjugate

open Arxiv1706_02824

private lemma integral_pow_four_gaussianReal_zero (v : NNReal) :
    ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v) = 3 * (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v)) ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianReal_zero_var]
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
    have h1 := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at h1
    simpa [integral_id_gaussianReal] using h1
  rw [hvar]
  have hmem2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hmem3 : Integrable (fun x : ℝ => x ^ 3) (gaussianReal 0 v) := by
    have hm := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) 3
    have hnorm := hm.integrable_norm_pow (by norm_num)
    refine hnorm.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    simp [Real.norm_eq_abs]
  have hmem4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
    have hm := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) 4
    have hnorm := hm.integrable_norm_pow (by norm_num)
    refine hnorm.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    simp [Real.norm_eq_abs]
  have hdens : ∀ {g : ℝ → ℝ}, Integrable g (gaussianReal 0 v) →
      Integrable (fun x : ℝ => gaussianPDFReal 0 v x * g x) volume ∧
      ∫ x : ℝ, g x ∂(gaussianReal 0 v) = ∫ x : ℝ, gaussianPDFReal 0 v x * g x := by
    intro g hg
    rw [gaussianReal_of_var_ne_zero 0 hv] at hg ⊢
    have h1 := (integrable_withDensity_iff_integrable_smul₀' (measurable_gaussianPDF 0 v).aemeasurable
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)).mp hg
    have h2 : (fun x : ℝ => (gaussianPDF 0 v x).toReal • g x) =
        (fun x : ℝ => gaussianPDFReal 0 v x * g x) := by
      ext x; simp [toReal_gaussianPDF]
    rw [h2] at h1
    refine ⟨h1, ?_⟩
    rw [integral_withDensity_eq_integral_toReal_smul₀ (measurable_gaussianPDF 0 v).aemeasurable
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    congr 1
  obtain ⟨hi2, heq2⟩ := hdens hmem2
  obtain ⟨hi3, _⟩ := hdens hmem3
  obtain ⟨hi4, heq4⟩ := hdens hmem4
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(v : ℝ) * (gaussianPDFReal 0 v t * t ^ 3))
      (gaussianPDFReal 0 v x * x ^ 4 - 3 * (v : ℝ) * (gaussianPDFReal 0 v x * x ^ 2)) x := by
    intro x
    have hpdf : HasDerivAt (gaussianPDFReal 0 v) (-(x / (v : ℝ)) * gaussianPDFReal 0 v x) x := by
      unfold gaussianPDFReal
      have harg : HasDerivAt (fun t : ℝ => -(t - 0) ^ 2 / (2 * (v : ℝ))) (-(x / (v : ℝ))) x := by
        have hd1 : HasDerivAt (fun t : ℝ => (t - 0) ^ 2) (2 * (x - 0) ^ (2 - 1) * 1) x :=
          ((hasDerivAt_id x).sub_const 0).pow 2
        have hd2 := (hd1.neg).div_const (2 * (v : ℝ))
        refine hd2.congr_deriv ?_
        field_simp [hvpos.ne']; ring
      have hd := (harg.exp).const_mul ((Real.sqrt (2 * π * (v : ℝ)))⁻¹)
      refine hd.congr_deriv ?_
      ring
    have hpow : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      simpa using (hasDerivAt_pow 3 x)
    have hmul := (hpdf.mul hpow).const_mul (-(v : ℝ))
    refine hmul.congr_deriv ?_
    field_simp [hvpos.ne']
    ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (hi4.sub (hi2.const_mul (3 * (v : ℝ)))) (hi3.const_mul (-(v : ℝ)))
  rw [integral_sub hi4 (hi2.const_mul (3 * (v : ℝ))), integral_const_mul] at hzero
  rw [← heq4, ← heq2, hvar] at hzero
  linarith

private lemma centered_gaussian_fourth_moment {Omega : Type*} [MeasurableSpace Omega]
    {P : Measure Omega} {Y : Omega → ℝ}
    (hG : HasGaussianLaw Y P) (h0 : ∫ w, Y w ∂P = 0) :
    ∫ w, Y w ^ 4 ∂P = 3 * (∫ w, Y w ^ 2 ∂P) ^ 2 := by
  have hmap := hG.map_eq_gaussianReal
  rw [h0] at hmap
  have h4 : ∫ w, Y w ^ 4 ∂P = ∫ x : ℝ, x ^ 4 ∂(P.map Y) :=
    (integral_map hG.aemeasurable (continuous_pow 4).aestronglyMeasurable).symm
  have h2 : ∫ w, Y w ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(P.map Y) :=
    (integral_map hG.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
  rw [h4, h2, hmap]
  exact integral_pow_four_gaussianReal_zero _

private lemma integrable_pow_four_of_gaussian {Omega : Type*} [MeasurableSpace Omega]
    {P : Measure Omega} {X : Omega → ℝ} (hX : HasGaussianLaw X P) :
    Integrable (fun w => X w ^ 4) P := by
  have hm := (hX.memLp (p := 4) (by norm_num)).integrable_norm_pow (by norm_num)
  refine hm.mono' (hX.aemeasurable.aestronglyMeasurable.pow 4) (Eventually.of_forall fun w => ?_)
  simp [Real.norm_eq_abs]

private lemma integrable_sq_mul_sq_of_gaussian {Omega : Type*} [MeasurableSpace Omega]
    {P : Measure Omega} {X Y : Omega → ℝ}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) :
    Integrable (fun w => X w ^ 2 * Y w ^ 2) P := by
  have hdom : Integrable (fun w => X w ^ 4 + Y w ^ 4) P :=
    (integrable_pow_four_of_gaussian hX).add (integrable_pow_four_of_gaussian hY)
  refine hdom.mono'
    ((hX.aemeasurable.aestronglyMeasurable.pow 2).mul (hY.aemeasurable.aestronglyMeasurable.pow 2))
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  nlinarith [sq_nonneg (X w ^ 2 - Y w ^ 2)]

private lemma gaussian_sq_mul_sq {Omega : Type*} [MeasurableSpace Omega]
    {P : Measure Omega} {X Y : Omega → ℝ}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P)
    (hadd : HasGaussianLaw (fun w => X w + Y w) P)
    (hsub : HasGaussianLaw (fun w => X w - Y w) P)
    (hX0 : ∫ w, X w ∂P = 0) (hY0 : ∫ w, Y w ∂P = 0) :
    ∫ w, X w ^ 2 * Y w ^ 2 ∂P =
      (∫ w, X w ^ 2 ∂P) * (∫ w, Y w ^ 2 ∂P) + 2 * (∫ w, X w * Y w ∂P) ^ 2 := by
  have hXi := hX.integrable
  have hYi := hY.integrable
  have hX2 : Integrable (fun w => X w ^ 2) P := hX.memLp_two.integrable_sq
  have hY2 : Integrable (fun w => Y w ^ 2) P := hY.memLp_two.integrable_sq
  have hXY : Integrable (fun w => X w * Y w) P := hX.memLp_two.integrable_mul hY.memLp_two
  have hX4 : Integrable (fun w => X w ^ 4) P := integrable_pow_four_of_gaussian hX
  have hY4 : Integrable (fun w => Y w ^ 4) P := integrable_pow_four_of_gaussian hY
  have hX2Y2 : Integrable (fun w => X w ^ 2 * Y w ^ 2) P := integrable_sq_mul_sq_of_gaussian hX hY
  have hadd4_int : Integrable (fun w => (X w + Y w) ^ 4) P := integrable_pow_four_of_gaussian hadd
  have hsub4_int : Integrable (fun w => (X w - Y w) ^ 4) P := integrable_pow_four_of_gaussian hsub
  have hadd0 : ∫ w, (X w + Y w) ∂P = 0 := by
    rw [integral_add hXi hYi, hX0, hY0, add_zero]
  have hsub0 : ∫ w, (X w - Y w) ∂P = 0 := by
    rw [integral_sub hXi hYi, hX0, hY0, sub_zero]
  have hmX := centered_gaussian_fourth_moment hX hX0
  have hmY := centered_gaussian_fourth_moment hY hY0
  have hmAdd := centered_gaussian_fourth_moment hadd hadd0
  have hmSub := centered_gaussian_fourth_moment hsub hsub0
  have hadd2 : ∫ w, (X w + Y w) ^ 2 ∂P =
      (∫ w, X w ^ 2 ∂P) + 2 * (∫ w, X w * Y w ∂P) + (∫ w, Y w ^ 2 ∂P) := by
    have hrew : (fun w => (X w + Y w) ^ 2) = fun w => (X w ^ 2 + 2 * (X w * Y w)) + Y w ^ 2 := by
      ext w; ring
    have hi1 : Integrable (fun w => X w ^ 2 + 2 * (X w * Y w)) P := hX2.add (hXY.const_mul 2)
    rw [hrew, integral_add hi1 hY2, integral_add hX2 (hXY.const_mul 2), integral_const_mul]
  have hsub2 : ∫ w, (X w - Y w) ^ 2 ∂P =
      (∫ w, X w ^ 2 ∂P) - 2 * (∫ w, X w * Y w ∂P) + (∫ w, Y w ^ 2 ∂P) := by
    have hrew : (fun w => (X w - Y w) ^ 2) = fun w => (X w ^ 2 - 2 * (X w * Y w)) + Y w ^ 2 := by
      ext w; ring
    have hi1 : Integrable (fun w => X w ^ 2 - 2 * (X w * Y w)) P := hX2.sub (hXY.const_mul 2)
    rw [hrew, integral_add hi1 hY2, integral_sub hX2 (hXY.const_mul 2), integral_const_mul]
  have hpol : ∫ w, ((X w + Y w) ^ 4 + (X w - Y w) ^ 4) ∂P =
      ∫ w, ((2 * X w ^ 4 + 12 * (X w ^ 2 * Y w ^ 2)) + 2 * Y w ^ 4) ∂P := by
    congr 1; ext w; ring
  have hrhs1 : Integrable (fun w => 2 * X w ^ 4 + 12 * (X w ^ 2 * Y w ^ 2)) P :=
    (hX4.const_mul 2).add (hX2Y2.const_mul 12)
  rw [integral_add hadd4_int hsub4_int, integral_add hrhs1 (hY4.const_mul 2),
    integral_add (hX4.const_mul 2) (hX2Y2.const_mul 12),
    integral_const_mul, integral_const_mul, integral_const_mul] at hpol
  rw [hmAdd, hmSub, hadd2, hsub2, hmX, hmY] at hpol
  linarith

private lemma circular_gaussian_fourth_moment' {Omega ι : Type*} [MeasurableSpace Omega]
    {P : Measure Omega} {U : ι → Omega → ℂ} (hU : IsCircularGaussian P U) (i j : ι) :
    Integrable (fun w => ‖U i w‖ ^ 2 * ‖U j w‖ ^ 2) P ∧
    ∫ w, ‖U i w‖ ^ 2 * ‖U j w‖ ^ 2 ∂P =
      (∫ w, ‖U i w‖ ^ 2 ∂P) * (∫ w, ‖U j w‖ ^ 2 ∂P) +
        ‖∫ w, U i w * conj (U j w) ∂P‖ ^ 2 := by
  let A1 : Omega → ℝ := fun w => (U i w).re
  let B1 : Omega → ℝ := fun w => (U i w).im
  let A2 : Omega → ℝ := fun w => (U j w).re
  let B2 : Omega → ℝ := fun w => (U j w).im
  have hpair : HasGaussianLaw (fun w => (U i w, U j w)) P := hU.1.hasGaussianLaw_prodMk
  let Lre1 : ℂ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let Lim1 : ℂ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let Lre2 : ℂ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let Lim2 : ℂ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hG : ∀ L : ℂ × ℂ →L[ℝ] ℝ, HasGaussianLaw (fun w => L (U i w, U j w)) P :=
    fun L => hpair.map_fun L
  have hA1 : HasGaussianLaw A1 P := hG Lre1
  have hB1 : HasGaussianLaw B1 P := hG Lim1
  have hA2 : HasGaussianLaw A2 P := hG Lre2
  have hB2 : HasGaussianLaw B2 P := hG Lim2
  have hre_int : ∀ {f : Omega → ℂ}, Integrable f P → (∫ w, f w ∂P).re = ∫ w, (f w).re ∂P :=
    fun hf => (Complex.reCLM.integral_comp_comm hf).symm
  have him_int : ∀ {f : Omega → ℂ}, Integrable f P → (∫ w, f w ∂P).im = ∫ w, (f w).im ∂P :=
    fun hf => (Complex.imCLM.integral_comp_comm hf).symm
  have hint_mul_re : ∀ {f g : Omega → ℝ}, HasGaussianLaw f P → HasGaussianLaw g P →
      Integrable (fun w => f w * g w) P := fun hf hg => hf.memLp_two.integrable_mul hg.memLp_two
  have hA1_0 : ∫ w, A1 w ∂P = 0 := by
    have h := congrArg Complex.re (hU.2.1 i)
    rw [hre_int (hU.1.hasGaussianLaw_eval i).integrable] at h
    simpa [A1] using h
  have hB1_0 : ∫ w, B1 w ∂P = 0 := by
    have h := congrArg Complex.im (hU.2.1 i)
    rw [him_int (hU.1.hasGaussianLaw_eval i).integrable] at h
    simpa [B1] using h
  have hA2_0 : ∫ w, A2 w ∂P = 0 := by
    have h := congrArg Complex.re (hU.2.1 j)
    rw [hre_int (hU.1.hasGaussianLaw_eval j).integrable] at h
    simpa [A2] using h
  have hB2_0 : ∫ w, B2 w ∂P = 0 := by
    have h := congrArg Complex.im (hU.2.1 j)
    rw [him_int (hU.1.hasGaussianLaw_eval j).integrable] at h
    simpa [B2] using h
  have hint_mul : ∀ k l : ι, Integrable (fun w => U k w * U l w) P := fun k l =>
    (hU.1.hasGaussianLaw_eval k).memLp_two.integrable_mul (hU.1.hasGaussianLaw_eval l).memLp_two
  have hAA_BB : ∀ k l : ι, ∫ w, (U k w).re * (U l w).re ∂P = ∫ w, (U k w).im * (U l w).im ∂P := by
    intro k l
    have h0 := congrArg Complex.re (hU.2.2 k l)
    rw [hre_int (hint_mul k l)] at h0
    have hrew : (fun w => (U k w * U l w).re) =
        fun w => (U k w).re * (U l w).re - (U k w).im * (U l w).im := by
      ext w; simp [Complex.mul_re]
    have hi_re : Integrable (fun w => (U k w).re * (U l w).re) P :=
      hint_mul_re ((hU.1.hasGaussianLaw_eval k).map_fun Complex.reCLM)
        ((hU.1.hasGaussianLaw_eval l).map_fun Complex.reCLM)
    have hi_im : Integrable (fun w => (U k w).im * (U l w).im) P :=
      hint_mul_re ((hU.1.hasGaussianLaw_eval k).map_fun Complex.imCLM)
        ((hU.1.hasGaussianLaw_eval l).map_fun Complex.imCLM)
    rw [hrew, integral_sub hi_re hi_im] at h0
    simp only [Complex.zero_re] at h0
    linarith
  have hAB_BA : ∫ w, A1 w * B2 w ∂P = -(∫ w, B1 w * A2 w ∂P) := by
    have h0 := congrArg Complex.im (hU.2.2 i j)
    rw [him_int (hint_mul i j)] at h0
    have hrew : (fun w => (U i w * U j w).im) = fun w => A1 w * B2 w + B1 w * A2 w := by
      ext w; simp [A1, B1, A2, B2, Complex.mul_im]
    rw [hrew, integral_add (hint_mul_re hA1 hB2) (hint_mul_re hB1 hA2)] at h0
    simp only [Complex.zero_im] at h0
    linarith
  have h11 : ∫ w, A1 w ^ 2 * A2 w ^ 2 ∂P =
      (∫ w, A1 w ^ 2 ∂P) * (∫ w, A2 w ^ 2 ∂P) + 2 * (∫ w, A1 w * A2 w ∂P) ^ 2 :=
    gaussian_sq_mul_sq hA1 hA2 (hG (Lre1 + Lre2)) (hG (Lre1 - Lre2)) hA1_0 hA2_0
  have h12 : ∫ w, A1 w ^ 2 * B2 w ^ 2 ∂P =
      (∫ w, A1 w ^ 2 ∂P) * (∫ w, B2 w ^ 2 ∂P) + 2 * (∫ w, A1 w * B2 w ∂P) ^ 2 :=
    gaussian_sq_mul_sq hA1 hB2 (hG (Lre1 + Lim2)) (hG (Lre1 - Lim2)) hA1_0 hB2_0
  have h21 : ∫ w, B1 w ^ 2 * A2 w ^ 2 ∂P =
      (∫ w, B1 w ^ 2 ∂P) * (∫ w, A2 w ^ 2 ∂P) + 2 * (∫ w, B1 w * A2 w ∂P) ^ 2 :=
    gaussian_sq_mul_sq hB1 hA2 (hG (Lim1 + Lre2)) (hG (Lim1 - Lre2)) hB1_0 hA2_0
  have h22 : ∫ w, B1 w ^ 2 * B2 w ^ 2 ∂P =
      (∫ w, B1 w ^ 2 ∂P) * (∫ w, B2 w ^ 2 ∂P) + 2 * (∫ w, B1 w * B2 w ∂P) ^ 2 :=
    gaussian_sq_mul_sq hB1 hB2 (hG (Lim1 + Lim2)) (hG (Lim1 - Lim2)) hB1_0 hB2_0
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hi11 : Integrable (fun w => A1 w ^ 2 * A2 w ^ 2) P := integrable_sq_mul_sq_of_gaussian hA1 hA2
  have hi12 : Integrable (fun w => A1 w ^ 2 * B2 w ^ 2) P := integrable_sq_mul_sq_of_gaussian hA1 hB2
  have hi21 : Integrable (fun w => B1 w ^ 2 * A2 w ^ 2) P := integrable_sq_mul_sq_of_gaussian hB1 hA2
  have hi22 : Integrable (fun w => B1 w ^ 2 * B2 w ^ 2) P := integrable_sq_mul_sq_of_gaussian hB1 hB2
  have hi11_12 : Integrable (fun w => A1 w ^ 2 * A2 w ^ 2 + A1 w ^ 2 * B2 w ^ 2) P := hi11.add hi12
  have hi11_21 : Integrable (fun w =>
      (A1 w ^ 2 * A2 w ^ 2 + A1 w ^ 2 * B2 w ^ 2) + B1 w ^ 2 * A2 w ^ 2) P := hi11_12.add hi21
  have hrew_prod : (fun w => ‖U i w‖ ^ 2 * ‖U j w‖ ^ 2) =
      fun w => ((A1 w ^ 2 * A2 w ^ 2 + A1 w ^ 2 * B2 w ^ 2) +
        B1 w ^ 2 * A2 w ^ 2) + B1 w ^ 2 * B2 w ^ 2 := by
    ext w; simp only [A1, B1, A2, B2, hnorm_sq]; ring
  refine ⟨by rw [hrew_prod]; exact hi11_21.add hi22, ?_⟩
  have hLHS : ∫ w, ‖U i w‖ ^ 2 * ‖U j w‖ ^ 2 ∂P =
      (∫ w, A1 w ^ 2 * A2 w ^ 2 ∂P) + (∫ w, A1 w ^ 2 * B2 w ^ 2 ∂P) +
      (∫ w, B1 w ^ 2 * A2 w ^ 2 ∂P) + (∫ w, B1 w ^ 2 * B2 w ^ 2 ∂P) := by
    rw [hrew_prod, integral_add hi11_21 hi22, integral_add hi11_12 hi21, integral_add hi11 hi12]
  have hI1 : ∫ w, ‖U i w‖ ^ 2 ∂P = (∫ w, A1 w ^ 2 ∂P) + (∫ w, B1 w ^ 2 ∂P) := by
    simp_rw [hnorm_sq]
    exact integral_add hA1.memLp_two.integrable_sq hB1.memLp_two.integrable_sq
  have hI2 : ∫ w, ‖U j w‖ ^ 2 ∂P = (∫ w, A2 w ^ 2 ∂P) + (∫ w, B2 w ^ 2 ∂P) := by
    simp_rw [hnorm_sq]
    exact integral_add hA2.memLp_two.integrable_sq hB2.memLp_two.integrable_sq
  have hconj_int : Integrable (fun w => U i w * conj (U j w)) P := by
    have hcj : MemLp (fun w => conj (U j w)) 2 P :=
      ((hU.1.hasGaussianLaw_eval j).map_fun Complex.conjCLE.toContinuousLinearMap).memLp_two
    exact (hU.1.hasGaussianLaw_eval i).memLp_two.integrable_mul hcj
  have hJre : (∫ w, U i w * conj (U j w) ∂P).re =
      (∫ w, A1 w * A2 w ∂P) + (∫ w, B1 w * B2 w ∂P) := by
    rw [hre_int hconj_int]
    have hrew : (fun w => (U i w * conj (U j w)).re) = fun w => A1 w * A2 w + B1 w * B2 w := by
      ext w; simp [A1, B1, A2, B2, Complex.mul_re]
    rw [hrew, integral_add (hint_mul_re hA1 hA2) (hint_mul_re hB1 hB2)]
  have hJim : (∫ w, U i w * conj (U j w) ∂P).im =
      (∫ w, B1 w * A2 w ∂P) - (∫ w, A1 w * B2 w ∂P) := by
    rw [him_int hconj_int]
    have hrew : (fun w => (U i w * conj (U j w)).im) = fun w => B1 w * A2 w - A1 w * B2 w := by
      ext w; simp [A1, B1, A2, B2, Complex.mul_im]; ring
    rw [hrew, integral_sub (hint_mul_re hB1 hA2) (hint_mul_re hA1 hB2)]
  have hEq1 : ∫ w, A1 w ^ 2 ∂P = ∫ w, B1 w ^ 2 ∂P := by
    simpa [A1, B1, sq] using hAA_BB i i
  have hEq2 : ∫ w, A2 w ^ 2 ∂P = ∫ w, B2 w ^ 2 ∂P := by
    simpa [A2, B2, sq] using hAA_BB j j
  have hEq12 : ∫ w, A1 w * A2 w ∂P = ∫ w, B1 w * B2 w ∂P := hAA_BB i j
  rw [hLHS, h11, h12, h21, h22, hI1, hI2, hnorm_sq, hJre, hJim, hEq1, hEq2, hEq12, hAB_BA]
  ring

private lemma integral_exp_boxcar_pos {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    ∫ t in Set.Ioc (-T / 2) (T / 2), Complex.exp (2 * π * Complex.I * ((ξ * t : ℝ) : ℂ)) =
      ((T * Real.sinc (π * ξ * T) : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_of_le (by linarith : -T / 2 ≤ T / 2)]
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, Real.sinc_zero]
    push_cast; ring
  · have hc : (2 * π * Complex.I * (ξ : ℂ)) ≠ 0 := by
      simp [pi_ne_zero, Complex.I_ne_zero, hξ]
    have hrew : (fun t : ℝ => Complex.exp (2 * π * Complex.I * ((ξ * t : ℝ) : ℂ))) =
        fun t : ℝ => Complex.exp ((2 * π * Complex.I * (ξ : ℂ)) * (t : ℂ)) := by
      ext t; congr 1; push_cast; ring
    rw [hrew, integral_exp_mul_complex hc]
    have hsin : Complex.exp ((2 * π * Complex.I * (ξ : ℂ)) * ((T / 2 : ℝ) : ℂ)) -
        Complex.exp ((2 * π * Complex.I * (ξ : ℂ)) * ((-T / 2 : ℝ) : ℂ)) =
        2 * Complex.I * Complex.sin ((π * ξ * T : ℝ) : ℂ) := by
      rw [Complex.sin]
      have h1 : (2 * π * Complex.I * (ξ : ℂ)) * ((T / 2 : ℝ) : ℂ) =
          ((π * ξ * T : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : (2 * π * Complex.I * (ξ : ℂ)) * ((-T / 2 : ℝ) : ℂ) =
          -(((π * ξ * T : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [h1, h2]
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    rw [hsin, ← Complex.ofReal_sin,
      Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero pi_ne_zero hξ) hT.ne')]
    push_cast
    field_simp [Complex.I_ne_zero, pi_ne_zero, hξ, hT.ne']

private lemma integral_exp_boxcar_neg {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    ∫ t in Set.Ioc (-T / 2) (T / 2), Complex.exp (-(2 * π * Complex.I * ((ξ * t : ℝ) : ℂ))) =
      ((T * Real.sinc (π * ξ * T) : ℝ) : ℂ) := by
  have hrew : (fun t : ℝ => Complex.exp (-(2 * π * Complex.I * ((ξ * t : ℝ) : ℂ)))) =
      fun t : ℝ => Complex.exp (2 * π * Complex.I * (((-ξ) * t : ℝ) : ℂ)) := by
    ext t; congr 1; push_cast; ring
  rw [hrew, integral_exp_boxcar_pos hT (-ξ)]
  have hneg : π * -ξ * T = -(π * ξ * T) := by ring
  rw [hneg, Real.sinc_neg]

theorem solution {Omega : Type*} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (U : ℝ × ℝ → Omega → ℂ) (hU : IsCircularGaussian P U)
    (hmeas : ∀ x : ℝ, Measurable (fun p : ℝ × Omega => U (x, p.1) p.2))
    (W : ℝ → ℝ → ℝ → ℂ) (hW : IsCrossSpectralDensity P U W)
    (T : ℝ) (hT : 0 < T) (x1 x2 : ℝ) :
    (∀ x : ℝ, ((∫ w, timeAvgIntensity U T x w ∂P : ℝ) : ℂ) = ∫ ν : ℝ, W x x ν) ∧
    ((∫ w, timeAvgIntensity U T x1 w * timeAvgIntensity U T x2 w ∂P : ℝ) : ℂ) =
      (∫ ν : ℝ, W x1 x1 ν) * (∫ ν : ℝ, W x2 x2 ν) + sincSqIntegral (W x1 x2) T ∧
    ((intensityAutocov P U T x1 x2 : ℝ) : ℂ) = sincSqIntegral (W x1 x2) T := by
  let S : Set ℝ := Set.Ioc (-T / 2) (T / 2)
  let μT : Measure ℝ := volume.restrict S
  have hμT_fin : IsFiniteMeasure μT := ⟨by
    simp [μT, S]⟩
  have hμT_real : μT.real Set.univ = T := by
    simp [μT, S, Measure.real, Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  have hmean_t : ∀ x t : ℝ, ((∫ w, ‖U (x, t) w‖ ^ 2 ∂P : ℝ) : ℂ) = ∫ ν : ℝ, W x x ν := by
    intro x t
    have h1 := (hW x x).2 t t
    simp only [sub_self, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h1
    have hrew : (fun w => U (x, t) w * conj (U (x, t) w)) = fun w => ((‖U (x, t) w‖ ^ 2 : ℝ) : ℂ) := by
      ext w; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hrew, integral_complex_ofReal] at h1
    exact h1
  have hmean_const : ∀ x t : ℝ, ∫ w, ‖U (x, t) w‖ ^ 2 ∂P = ∫ w, ‖U (x, 0) w‖ ^ 2 ∂P := by
    intro x t
    exact Complex.ofReal_injective ((hmean_t x t).trans (hmean_t x 0).symm)
  have hpart1 : ∀ x : ℝ, ((∫ w, timeAvgIntensity U T x w ∂P : ℝ) : ℂ) = ∫ ν : ℝ, W x x ν := by
    intro x
    let Ix : ℝ := ∫ w, ‖U (x, 0) w‖ ^ 2 ∂P
    have hjoint : Integrable (fun p : ℝ × Omega => ‖U (x, p.1) p.2‖ ^ 2) (μT.prod P) := by
      rw [integrable_prod_iff (((hmeas x).norm.pow_const 2).aestronglyMeasurable)]
      refine ⟨Eventually.of_forall fun t => (hU.1.hasGaussianLaw_eval (x, t)).memLp_two.norm.integrable_sq, ?_⟩
      have hrew : (fun t : ℝ => ∫ w, ‖‖U (x, t) w‖ ^ 2‖ ∂P) = fun _ => Ix := by
        ext t
        have hnn : (fun w => ‖‖U (x, t) w‖ ^ 2‖) = fun w => ‖U (x, t) w‖ ^ 2 := by
          ext w; exact Real.norm_of_nonneg (sq_nonneg _)
        rw [hnn]
        exact hmean_const x t
      rw [hrew]
      exact integrable_const Ix
    have hIeq : ∫ w, timeAvgIntensity U T x w ∂P = Ix := by
      have hrew : (fun w => timeAvgIntensity U T x w) =
          fun w => T⁻¹ * ∫ t, ‖U (x, t) w‖ ^ 2 ∂μT := by
        ext w; unfold timeAvgIntensity
        rw [intervalIntegral.integral_of_le (by linarith : -T / 2 ≤ T / 2)]
      rw [hrew, integral_const_mul, ← integral_integral_swap hjoint]
      simp_rw [hmean_const x]
      rw [integral_const, smul_eq_mul, hμT_real]
      dsimp only [Ix]
      field_simp [hT.ne']
    rw [hIeq]
    exact hmean_t x 0
  have hpart2 : ((∫ w, timeAvgIntensity U T x1 w * timeAvgIntensity U T x2 w ∂P : ℝ) : ℂ) =
      (∫ ν : ℝ, W x1 x1 ν) * (∫ ν : ℝ, W x2 x2 ν) + sincSqIntegral (W x1 x2) T := by
    let I1 : ℝ := ∫ w, ‖U (x1, 0) w‖ ^ 2 ∂P
    let I2 : ℝ := ∫ w, ‖U (x2, 0) w‖ ^ 2 ∂P
    let g : ℝ × ℝ → ℝ := fun p => ‖∫ w, U (x1, p.1) w * conj (U (x2, p.2) w) ∂P‖ ^ 2
    have h4 : ∀ p : ℝ × ℝ,
        Integrable (fun w => ‖U (x1, p.1) w‖ ^ 2 * ‖U (x2, p.2) w‖ ^ 2) P ∧
        ∫ w, ‖U (x1, p.1) w‖ ^ 2 * ‖U (x2, p.2) w‖ ^ 2 ∂P = I1 * I2 + g p := by
      intro p
      obtain ⟨hint, heq⟩ := circular_gaussian_fourth_moment' hU (x1, p.1) (x2, p.2)
      refine ⟨hint, ?_⟩
      rw [heq, hmean_const x1 p.1, hmean_const x2 p.2]
    have hg_eq : ∀ p : ℝ × ℝ,
        g p = ‖∫ ν : ℝ, W x1 x2 ν * Complex.exp (2 * π * Complex.I * ((ν * (p.1 - p.2) : ℝ) : ℂ))‖ ^ 2 := by
      intro p; dsimp only [g]; rw [(hW x1 x2).2 p.1 p.2]
    have hg_bound : ∀ p : ℝ × ℝ, g p ≤ (∫ ν : ℝ, ‖W x1 x2 ν‖) ^ 2 := by
      intro p
      rw [hg_eq p]
      have h1 : ‖∫ ν : ℝ, W x1 x2 ν * Complex.exp (2 * π * Complex.I * ((ν * (p.1 - p.2) : ℝ) : ℂ))‖ ≤
          ∫ ν : ℝ, ‖W x1 x2 ν‖ := by
        calc ‖∫ ν : ℝ, W x1 x2 ν * Complex.exp (2 * π * Complex.I * ((ν * (p.1 - p.2) : ℝ) : ℂ))‖
            ≤ ∫ ν : ℝ, ‖W x1 x2 ν * Complex.exp (2 * π * Complex.I * ((ν * (p.1 - p.2) : ℝ) : ℂ))‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ ν : ℝ, ‖W x1 x2 ν‖ := by
              congr 1; ext ν
              rw [norm_mul]
              have hexp : ‖Complex.exp (2 * π * Complex.I * ((ν * (p.1 - p.2) : ℝ) : ℂ))‖ = 1 := by
                have hrew : 2 * π * Complex.I * ((ν * (p.1 - p.2) : ℝ) : ℂ) =
                    ((2 * π * (ν * (p.1 - p.2)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
                rw [hrew, Complex.norm_exp_ofReal_mul_I]
              rw [hexp, mul_one]
      have hnn : 0 ≤ ‖∫ ν : ℝ, W x1 x2 ν * Complex.exp (2 * π * Complex.I * ((ν * (p.1 - p.2) : ℝ) : ℂ))‖ :=
        norm_nonneg _
      nlinarith
    have hmeas_prod : Measurable (fun q : (ℝ × ℝ) × Omega =>
        ‖U (x1, q.1.1) q.2‖ ^ 2 * ‖U (x2, q.1.2) q.2‖ ^ 2) := by
      have hm1 : Measurable (fun q : (ℝ × ℝ) × Omega => U (x1, q.1.1) q.2) :=
        (hmeas x1).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      have hm2 : Measurable (fun q : (ℝ × ℝ) × Omega => U (x2, q.1.2) q.2) :=
        (hmeas x2).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      exact (hm1.norm.pow_const 2).mul (hm2.norm.pow_const 2)
    have hjoint2 : Integrable (fun q : (ℝ × ℝ) × Omega =>
        ‖U (x1, q.1.1) q.2‖ ^ 2 * ‖U (x2, q.1.2) q.2‖ ^ 2) ((μT.prod μT).prod P) := by
      rw [integrable_prod_iff hmeas_prod.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun p => (h4 p).1, ?_⟩
      have hrew : (fun p : ℝ × ℝ => ∫ w, ‖‖U (x1, p.1) w‖ ^ 2 * ‖U (x2, p.2) w‖ ^ 2‖ ∂P) =
          fun p => I1 * I2 + g p := by
        ext p
        have hnn : (fun w => ‖‖U (x1, p.1) w‖ ^ 2 * ‖U (x2, p.2) w‖ ^ 2‖) =
            fun w => ‖U (x1, p.1) w‖ ^ 2 * ‖U (x2, p.2) w‖ ^ 2 := by
          ext w; exact Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        rw [hnn]; exact (h4 p).2
      rw [hrew]
      have hmeas_g : AEStronglyMeasurable (fun p : ℝ × ℝ => I1 * I2 + g p) (μT.prod μT) := by
        have hsm : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (w : Omega) =>
            ‖U (x1, p.1) w‖ ^ 2 * ‖U (x2, p.2) w‖ ^ 2) := hmeas_prod.stronglyMeasurable
        have h1 := hsm.integral_prod_right (ν := P)
        refine h1.aestronglyMeasurable.congr (Eventually.of_forall fun p => (h4 p).2)
      refine (integrable_const (I1 * I2 + (∫ ν : ℝ, ‖W x1 x2 ν‖) ^ 2)).mono' hmeas_g
        (Eventually.of_forall fun p => ?_)
      have hnn : 0 ≤ I1 * I2 + g p := by
        rw [← (h4 p).2]
        exact integral_nonneg fun w => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      linarith [hg_bound p]
    have hprod_eval : ∫ w, timeAvgIntensity U T x1 w * timeAvgIntensity U T x2 w ∂P =
        I1 * I2 + (T⁻¹ * T⁻¹) * ∫ p : ℝ × ℝ, g p ∂(μT.prod μT) := by
      have hrew : (fun w => timeAvgIntensity U T x1 w * timeAvgIntensity U T x2 w) =
          fun w => (T⁻¹ * T⁻¹) * ∫ p : ℝ × ℝ, ‖U (x1, p.1) w‖ ^ 2 * ‖U (x2, p.2) w‖ ^ 2 ∂(μT.prod μT) := by
        ext w
        unfold timeAvgIntensity
        rw [intervalIntegral.integral_of_le (by linarith : -T / 2 ≤ T / 2),
          intervalIntegral.integral_of_le (by linarith : -T / 2 ≤ T / 2),
          integral_prod_mul (f := fun t1 => ‖U (x1, t1) w‖ ^ 2) (g := fun t2 => ‖U (x2, t2) w‖ ^ 2)]
        ring
      rw [hrew, integral_const_mul, ← integral_integral_swap hjoint2]
      have hinner : (fun p : ℝ × ℝ => ∫ w, ‖U (x1, p.1) w‖ ^ 2 * ‖U (x2, p.2) w‖ ^ 2 ∂P) =
          fun p => I1 * I2 + g p := by
        ext p; exact (h4 p).2
      rw [hinner]
      have hg_int : Integrable g (μT.prod μT) := by
        have h1 := (integrable_prod_iff hmeas_prod.aestronglyMeasurable).mp hjoint2 |>.2
        have h2 : Integrable (fun p : ℝ × ℝ => I1 * I2 + g p) (μT.prod μT) := by
          refine h1.congr (Eventually.of_forall fun p => ?_)
          dsimp only
          have hnn : (fun w => ‖‖U (x1, p.1) w‖ ^ 2 * ‖U (x2, p.2) w‖ ^ 2‖) =
              fun w => ‖U (x1, p.1) w‖ ^ 2 * ‖U (x2, p.2) w‖ ^ 2 := by
            ext w; exact Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          rw [hnn]; exact (h4 p).2
        exact (h2.sub (integrable_const (I1 * I2))).congr (Eventually.of_forall fun p => by simp)
      rw [integral_add (integrable_const (I1 * I2)) hg_int, integral_const, smul_eq_mul]
      have hprod_real : (μT.prod μT).real Set.univ = T * T := by
        rw [← Set.univ_prod_univ, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
        change μT.real Set.univ * μT.real Set.univ = T * T
        rw [hμT_real]
      rw [hprod_real]
      field_simp [hT.ne']
    rw [hprod_eval]
    push_cast
    rw [hmean_t x1 0, hmean_t x2 0]
    congr 1
    rw [← integral_complex_ofReal]
    have hg_expand : ∀ p : ℝ × ℝ,
        ((g p : ℝ) : ℂ) = ∫ q : ℝ × ℝ,
          (W x1 x2 q.1 * conj (W x1 x2 q.2)) *
            Complex.exp (2 * π * Complex.I * (((q.1 - q.2) * p.1 : ℝ) : ℂ)) *
            Complex.exp (-(2 * π * Complex.I * (((q.1 - q.2) * p.2 : ℝ) : ℂ)))
          ∂(volume.prod volume) := by
      intro p
      rw [hg_eq p, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      have hWint := (hW x1 x2).1
      have h1int : Integrable (fun ν : ℝ => W x1 x2 ν * Complex.exp (2 * π * Complex.I * ((ν * (p.1 - p.2) : ℝ) : ℂ))) volume := by
        refine hWint.norm.mono' ?_ (Eventually.of_forall fun ν => ?_)
        · exact hWint.aestronglyMeasurable.mul (by fun_prop : Continuous fun ν : ℝ =>
            Complex.exp (2 * π * Complex.I * ((ν * (p.1 - p.2) : ℝ) : ℂ))).aestronglyMeasurable
        · rw [norm_mul]
          have hexp : ‖Complex.exp (2 * π * Complex.I * ((ν * (p.1 - p.2) : ℝ) : ℂ))‖ = 1 := by
            have hrew : 2 * π * Complex.I * ((ν * (p.1 - p.2) : ℝ) : ℂ) =
                ((2 * π * (ν * (p.1 - p.2)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [hrew, Complex.norm_exp_ofReal_mul_I]
          rw [hexp, mul_one]
      have hconj : conj (∫ ν : ℝ, W x1 x2 ν * Complex.exp (2 * π * Complex.I * ((ν * (p.1 - p.2) : ℝ) : ℂ))) =
          ∫ ν : ℝ, conj (W x1 x2 ν) * Complex.exp (-(2 * π * Complex.I * ((ν * (p.1 - p.2) : ℝ) : ℂ))) := by
        rw [← integral_conj]
        congr 1; ext ν
        simp only [map_mul, ← Complex.exp_conj]
        congr 2
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
        ring
      rw [hconj, ← integral_prod_mul]
      congr 1; ext q
      have hexp_eq : Complex.exp (2 * π * Complex.I * ((q.1 * (p.1 - p.2) : ℝ) : ℂ)) *
          Complex.exp (-(2 * π * Complex.I * ((q.2 * (p.1 - p.2) : ℝ) : ℂ))) =
          Complex.exp (2 * π * Complex.I * (((q.1 - q.2) * p.1 : ℝ) : ℂ)) *
          Complex.exp (-(2 * π * Complex.I * (((q.1 - q.2) * p.2 : ℝ) : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc (W x1 x2 q.1 * Complex.exp (2 * π * Complex.I * ((q.1 * (p.1 - p.2) : ℝ) : ℂ))) *
            (conj (W x1 x2 q.2) * Complex.exp (-(2 * π * Complex.I * ((q.2 * (p.1 - p.2) : ℝ) : ℂ))))
          = (W x1 x2 q.1 * conj (W x1 x2 q.2)) *
            (Complex.exp (2 * π * Complex.I * ((q.1 * (p.1 - p.2) : ℝ) : ℂ)) *
              Complex.exp (-(2 * π * Complex.I * ((q.2 * (p.1 - p.2) : ℝ) : ℂ)))) := by ring
        _ = _ := by rw [hexp_eq]; ring
    simp_rw [hg_expand]
    have hF_int : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
        (W x1 x2 pq.2.1 * conj (W x1 x2 pq.2.2)) *
          Complex.exp (2 * π * Complex.I * (((pq.2.1 - pq.2.2) * pq.1.1 : ℝ) : ℂ)) *
          Complex.exp (-(2 * π * Complex.I * (((pq.2.1 - pq.2.2) * pq.1.2 : ℝ) : ℂ))))
        ((μT.prod μT).prod (volume.prod volume)) := by
      have hWint := (hW x1 x2).1
      have hdom : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => ‖W x1 x2 pq.2.1‖ * ‖W x1 x2 pq.2.2‖)
          ((μT.prod μT).prod (volume.prod volume)) := by
        have h1 : Integrable (fun q : ℝ × ℝ => ‖W x1 x2 q.1‖ * ‖W x1 x2 q.2‖) (volume.prod volume) :=
          hWint.norm.mul_prod hWint.norm
        exact (integrable_const (1 : ℝ)).mul_prod h1 |>.congr (Eventually.of_forall fun _ => by simp)
      have hmeasF : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
          (W x1 x2 pq.2.1 * conj (W x1 x2 pq.2.2)) *
            Complex.exp (2 * π * Complex.I * (((pq.2.1 - pq.2.2) * pq.1.1 : ℝ) : ℂ)) *
            Complex.exp (-(2 * π * Complex.I * (((pq.2.1 - pq.2.2) * pq.1.2 : ℝ) : ℂ))))
          ((μT.prod μT).prod (volume.prod volume)) := by
        have hm1 : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => W x1 x2 pq.2.1)
            ((μT.prod μT).prod (volume.prod volume)) :=
          hWint.aestronglyMeasurable.comp_fst.comp_snd
        have hm2 : AEStronglyMeasurable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => conj (W x1 x2 pq.2.2))
            ((μT.prod μT).prod (volume.prod volume)) :=
          (Complex.continuous_conj.comp_aestronglyMeasurable hWint.aestronglyMeasurable).comp_snd.comp_snd
        have hm3 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
            Complex.exp (2 * π * Complex.I * (((pq.2.1 - pq.2.2) * pq.1.1 : ℝ) : ℂ))) := by fun_prop
        have hm4 : Continuous (fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
            Complex.exp (-(2 * π * Complex.I * (((pq.2.1 - pq.2.2) * pq.1.2 : ℝ) : ℂ)))) := by fun_prop
        exact ((hm1.mul hm2).mul hm3.aestronglyMeasurable).mul hm4.aestronglyMeasurable
      refine hdom.mono' hmeasF (Eventually.of_forall fun pq => ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
      have he1 : ‖Complex.exp (2 * π * Complex.I * (((pq.2.1 - pq.2.2) * pq.1.1 : ℝ) : ℂ))‖ = 1 := by
        have hrew : 2 * π * Complex.I * (((pq.2.1 - pq.2.2) * pq.1.1 : ℝ) : ℂ) =
            ((2 * π * ((pq.2.1 - pq.2.2) * pq.1.1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      have he2 : ‖Complex.exp (-(2 * π * Complex.I * (((pq.2.1 - pq.2.2) * pq.1.2 : ℝ) : ℂ)))‖ = 1 := by
        have hrew : -(2 * π * Complex.I * (((pq.2.1 - pq.2.2) * pq.1.2 : ℝ) : ℂ)) =
            ((-(2 * π * ((pq.2.1 - pq.2.2) * pq.1.2)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      rw [he1, he2, mul_one, mul_one]
    rw [integral_integral_swap hF_int]
    have hinner_q : ∀ q : ℝ × ℝ,
        ∫ p : ℝ × ℝ,
          (W x1 x2 q.1 * conj (W x1 x2 q.2)) *
            Complex.exp (2 * π * Complex.I * (((q.1 - q.2) * p.1 : ℝ) : ℂ)) *
            Complex.exp (-(2 * π * Complex.I * (((q.1 - q.2) * p.2 : ℝ) : ℂ)))
          ∂(μT.prod μT) =
        W x1 x2 q.1 * conj (W x1 x2 q.2) *
          (((T ^ 2 * Real.sinc (π * (q.1 - q.2) * T) ^ 2 : ℝ) : ℂ)) := by
      intro q
      have hrew : (fun p : ℝ × ℝ =>
          (W x1 x2 q.1 * conj (W x1 x2 q.2)) *
            Complex.exp (2 * π * Complex.I * (((q.1 - q.2) * p.1 : ℝ) : ℂ)) *
            Complex.exp (-(2 * π * Complex.I * (((q.1 - q.2) * p.2 : ℝ) : ℂ)))) =
          fun p : ℝ × ℝ =>
            (W x1 x2 q.1 * conj (W x1 x2 q.2)) *
              (Complex.exp (2 * π * Complex.I * (((q.1 - q.2) * p.1 : ℝ) : ℂ)) *
                Complex.exp (-(2 * π * Complex.I * (((q.1 - q.2) * p.2 : ℝ) : ℂ)))) := by
        ext p; ring
      rw [hrew, integral_const_mul,
        integral_prod_mul (f := fun t1 : ℝ => Complex.exp (2 * π * Complex.I * (((q.1 - q.2) * t1 : ℝ) : ℂ)))
          (g := fun t2 : ℝ => Complex.exp (-(2 * π * Complex.I * (((q.1 - q.2) * t2 : ℝ) : ℂ)))),
        integral_exp_boxcar_pos hT (q.1 - q.2), integral_exp_boxcar_neg hT (q.1 - q.2)]
      push_cast; ring
    simp_rw [hinner_q]
    have hq_int : Integrable (fun q : ℝ × ℝ =>
        W x1 x2 q.1 * conj (W x1 x2 q.2) * ((T ^ 2 * Real.sinc (π * (q.1 - q.2) * T) ^ 2 : ℝ) : ℂ))
        (volume.prod volume) := by
      have hWint := (hW x1 x2).1
      have hdom : Integrable (fun q : ℝ × ℝ => T ^ 2 * (‖W x1 x2 q.1‖ * ‖W x1 x2 q.2‖))
          (volume.prod volume) :=
        (hWint.norm.mul_prod hWint.norm).const_mul (T ^ 2)
      have hmeasq : AEStronglyMeasurable (fun q : ℝ × ℝ =>
          W x1 x2 q.1 * conj (W x1 x2 q.2) * ((T ^ 2 * Real.sinc (π * (q.1 - q.2) * T) ^ 2 : ℝ) : ℂ))
          (volume.prod volume) := by
        have hm1 : AEStronglyMeasurable (fun q : ℝ × ℝ => W x1 x2 q.1) (volume.prod volume) :=
          hWint.aestronglyMeasurable.comp_fst
        have hm2 : AEStronglyMeasurable (fun q : ℝ × ℝ => conj (W x1 x2 q.2)) (volume.prod volume) :=
          (Complex.continuous_conj.comp_aestronglyMeasurable hWint.aestronglyMeasurable).comp_snd
        have hm3 : Continuous (fun q : ℝ × ℝ =>
            ((T ^ 2 * Real.sinc (π * (q.1 - q.2) * T) ^ 2 : ℝ) : ℂ)) := by
          exact Complex.continuous_ofReal.comp
            (continuous_const.mul ((Real.continuous_sinc.comp
              ((continuous_const.mul (continuous_fst.sub continuous_snd)).mul continuous_const)).pow 2))
        exact (hm1.mul hm2).mul hm3.aestronglyMeasurable
      refine hdom.mono' hmeasq (Eventually.of_forall fun q => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg T) (sq_nonneg _))]
      have hsinc : Real.sinc (π * (q.1 - q.2) * T) ^ 2 ≤ 1 := by
        have h := Real.abs_sinc_le_one (π * (q.1 - q.2) * T)
        nlinarith [sq_abs (Real.sinc (π * (q.1 - q.2) * T)), abs_nonneg (Real.sinc (π * (q.1 - q.2) * T))]
      have h1 : T ^ 2 * Real.sinc (π * (q.1 - q.2) * T) ^ 2 ≤ T ^ 2 := by nlinarith [sq_nonneg T]
      calc ‖W x1 x2 q.1‖ * ‖W x1 x2 q.2‖ * (T ^ 2 * Real.sinc (π * (q.1 - q.2) * T) ^ 2)
          ≤ ‖W x1 x2 q.1‖ * ‖W x1 x2 q.2‖ * T ^ 2 := by
            exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = T ^ 2 * (‖W x1 x2 q.1‖ * ‖W x1 x2 q.2‖) := by ring
    rw [integral_prod _ hq_int, ← integral_const_mul]
    unfold sincSqIntegral
    congr 1; ext ν1
    rw [← integral_const_mul]
    congr 1; ext ν2
    have hTne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    push_cast
    field_simp [hTne]
  refine ⟨hpart1, hpart2, ?_⟩
  unfold intensityAutocov
  push_cast
  rw [hpart1 x1, hpart1 x2, hpart2]
  ring
