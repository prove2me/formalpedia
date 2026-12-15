-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Frontier30.P07.ancilla_pure_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:48:35.425791+00:00
-- url     : https://prove2.me/submissions/c6d39429-03c6-4137-b90d-2c720e967ca2

import Definitions.hex_93.hex_59.Def_QAlgorithms_Papers_Independent_Frontier30_P07

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexOrder ENNReal

namespace P07Sol
open QAlgorithms.Papers.Independent.Frontier30.P07

def rho (Nc : ℝ) (z : ℂ) : ℝ := (Real.pi * Nc)⁻¹ * Real.exp (-Complex.normSq z / Nc)

def mult (Nc : ℝ) (z1 z2 : ℂ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((2 * (star z1 * (z + z2 / 2)).re : ℝ) : ℂ) -
        (((star z2 * (z + z2 / 2)).re / Nc : ℝ) : ℂ))

lemma measurable_noiseDensity (Nc : ℝ) : Measurable (noiseDensity Nc) := by
  unfold noiseDensity; fun_prop

lemma noiseDensity_ne_zero {Nc : ℝ} (hNc : 0 < Nc) (z : ℂ) : noiseDensity Nc z ≠ 0 := by
  unfold noiseDensity; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity

lemma vol_ac {Nc : ℝ} (hNc : 0 < Nc) : (volume : Measure ℂ) ≪ noiseMeasure Nc :=
  withDensity_absolutelyContinuous' (measurable_noiseDensity Nc).aemeasurable
    (Eventually.of_forall (noiseDensity_ne_zero hNc))

lemma qmp {Nc : ℝ} (hNc : 0 < Nc) (c : ℂ) :
    Measure.QuasiMeasurePreserving (fun x : ℂ => x + c) (noiseMeasure Nc) (noiseMeasure Nc) := by
  refine ⟨measurable_add_const c, ?_⟩
  have h1 : (noiseMeasure Nc) ≪ volume := withDensity_absolutelyContinuous _ _
  have h2 := (h1.map (measurable_add_const c))
  rw [(measurePreserving_add_right volume c).map_eq] at h2
  exact h2.trans (vol_ac hNc)

-- Gaussian integral in coordinates
lemma gauss_integral {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) :
    ∫ x : ℂ, ((rho Nc x : ℝ) : ℂ) * mult Nc z1 z2 x =
      Complex.exp (((-Nc * Complex.normSq z1 - Complex.normSq z2 / (4 * Nc) : ℝ) : ℂ)) := by
  rw [← Complex.volume_preserving_equiv_pi.symm.integral_comp
    Complex.measurableEquivPi.symm.measurableEmbedding]
  have hb : 0 < ((1 / Nc : ℝ) : ℂ).re := by simp; positivity
  have key := GaussianFourier.integral_cexp_neg_mul_sum_add (ι := Fin 2) hb
    ![2 * Complex.I * z1.re - ((z2.re / Nc : ℝ) : ℂ), 2 * Complex.I * z1.im - ((z2.im / Nc : ℝ) : ℂ)]
  have hpt : ∀ v : Fin 2 → ℝ, ((rho Nc (Complex.measurableEquivPi.symm v) : ℝ) : ℂ) *
      mult Nc z1 z2 (Complex.measurableEquivPi.symm v) =
      (((Real.pi * Nc)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((z1.re * z2.re + z1.im * z2.im : ℝ) : ℂ)
        - (((z2.re ^ 2 + z2.im ^ 2) / (2 * Nc) : ℝ) : ℂ)) *
      Complex.exp (-((1 / Nc : ℝ) : ℂ) * ∑ i, ((v i : ℝ) : ℂ) ^ 2 +
        ∑ i, ![2 * Complex.I * z1.re - ((z2.re / Nc : ℝ) : ℂ), 2 * Complex.I * z1.im - ((z2.im / Nc : ℝ) : ℂ)] i * v i) := by
    intro v
    rw [Complex.measurableEquivPi_symm_apply, rho, mult, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, mul_assoc,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    simp only [sq]
    apply Complex.ext <;> simp only [Fin.sum_univ_two, Complex.normSq_apply, Complex.add_re,
      Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat,
      Complex.im_ofNat] <;> field_simp <;> ring
  simp_rw [hpt]
  rw [integral_const_mul, key]
  have hc : ((Fintype.card (Fin 2) : ℂ) / 2) = 1 := by simp
  have hpi : (Real.pi : ℂ) / ((1 / Nc : ℝ) : ℂ) = (((Real.pi * Nc) : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [hc, Complex.cpow_one, hpi, show ∀ a b c d : ℂ, a * b * (c * d) = (a * c) * (b * d) by
    intros; ring, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one,
    one_mul, ← Complex.exp_add]
  congr 1
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

lemma rho_nonneg {Nc : ℝ} (hNc : 0 < Nc) (z : ℂ) : 0 ≤ rho Nc z := by unfold rho; positivity

lemma integral_rho {Nc : ℝ} (hNc : 0 < Nc) : ∫ x : ℂ, rho Nc x = 1 := by
  have h := gauss_integral hNc 0 0
  simp only [mult, star_zero, zero_mul, Complex.zero_re, mul_zero, Complex.ofReal_zero,
    zero_div, sub_zero, Complex.exp_zero, mul_one, map_zero, neg_mul,
    zero_sub, Complex.normSq_zero, neg_zero] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

lemma integrable_rho {Nc : ℝ} (hNc : 0 < Nc) : Integrable (rho Nc) :=
  Integrable.of_integral_ne_zero (by rw [integral_rho hNc]; norm_num)

lemma noiseMeasure_univ {Nc : ℝ} (hNc : 0 < Nc) : noiseMeasure Nc Set.univ = 1 := by
  rw [noiseMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have : noiseDensity Nc = fun z => ENNReal.ofReal (rho Nc z) := rfl
  rw [this, ← ofReal_integral_eq_lintegral_ofReal (integrable_rho hNc)
    (Eventually.of_forall (rho_nonneg hNc)), integral_rho hNc, ENNReal.ofReal_one]

instance isProb {Nc : ℝ} [h : Fact (0 < Nc)] : IsProbabilityMeasure (noiseMeasure Nc) :=
  ⟨noiseMeasure_univ h.out⟩

lemma rho_mult {Nc : ℝ} (hNc : 0 < Nc) (z1 c x : ℂ) :
    ENNReal.ofReal (rho Nc x) * ‖mult Nc z1 c x‖ₑ ^ 2 = ENNReal.ofReal (rho Nc (x + c)) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (rho_nonneg hNc x)]
  congr 1
  rw [mult, Complex.norm_exp, rho, rho, mul_assoc, sq, ← Real.exp_add, ← Real.exp_add]
  congr 2
  simp [Complex.normSq_apply]
  field_simp
  ring

lemma transport {Nc : ℝ} (hNc : 0 < Nc) (z1 c : ℂ) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (x + c) * ‖mult Nc z1 c x‖ₑ ^ 2 ∂noiseMeasure Nc = ∫⁻ x, g x ∂noiseMeasure Nc := by
  have hm : Measurable (fun x => ‖mult Nc z1 c x‖ₑ ^ 2) := by unfold mult; fun_prop
  rw [noiseMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_noiseDensity Nc)
    (by exact (hg.comp (measurable_add_const c)).mul hm),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_noiseDensity Nc) hg]
  have : noiseDensity Nc = fun z => ENNReal.ofReal (rho Nc z) := rfl
  simp only [this, Pi.mul_apply]
  have h2 : ∀ x, ENNReal.ofReal (rho Nc x) * (g (x + c) * ‖mult Nc z1 c x‖ₑ ^ 2) =
      (fun y => ENNReal.ofReal (rho Nc y) * g y) (x + c) := by
    intro x; simp only; rw [← rho_mult hNc z1 c x]; ring
  simp_rw [h2]
  exact lintegral_add_right_eq_self (fun y => ENNReal.ofReal (rho Nc y) * g y) c

def wfun (Nc : ℝ) (z1 z2 : ℂ) (f : ℂ → ℂ) : ℂ → ℂ := fun x => f (x + z2) * mult Nc z1 z2 x

lemma continuous_mult (Nc : ℝ) (z1 z2 : ℂ) : Continuous (mult Nc z1 z2) := by
  unfold mult; fun_prop

lemma eLpNorm_wfun {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) {f : ℂ → ℂ} (hf : Measurable f) :
    eLpNorm (wfun Nc z1 z2 f) 2 (noiseMeasure Nc) = eLpNorm f 2 (noiseMeasure Nc) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  simp only [wfun, ENNReal.toReal_ofNat, ENNReal.rpow_two, enorm_mul, mul_pow]
  exact transport hNc z1 z2 (g := fun y => ‖f y‖ₑ ^ 2) (by fun_prop)

lemma memLp_wfun {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) (ψ : Environment Nc) :
    MemLp (wfun Nc z1 z2 ψ) 2 (noiseMeasure Nc) := by
  refine ⟨?_, ?_⟩
  · exact (((Lp.stronglyMeasurable ψ).comp_measurable (measurable_add_const z2)).mul
      (continuous_mult Nc z1 z2).stronglyMeasurable).aestronglyMeasurable
  · rw [eLpNorm_wfun hNc z1 z2 (Lp.stronglyMeasurable ψ).measurable]
    exact Lp.eLpNorm_lt_top ψ

lemma wfun_congr {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) {f g : ℂ → ℂ}
    (h : f =ᵐ[noiseMeasure Nc] g) :
    wfun Nc z1 z2 f =ᵐ[noiseMeasure Nc] wfun Nc z1 z2 g := by
  have := (qmp hNc z2).ae_eq_comp h
  filter_upwards [this] with x hx
  simp only [wfun]
  simp only [Function.comp] at hx
  rw [hx]

def Wl {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) : Environment Nc →ₗ[ℂ] Environment Nc where
  toFun ψ := (memLp_wfun hNc z1 z2 ψ).toLp
  map_add' ψ φ := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [wfun_congr hNc z1 z2 (Lp.coeFn_add ψ φ)] with x hx
    rw [hx]; simp [wfun, add_mul]
  map_smul' c ψ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [wfun_congr hNc z1 z2 (Lp.coeFn_smul c ψ)] with x hx
    rw [hx]; simp [wfun, mul_assoc]

lemma norm_Wl {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) (ψ : Environment Nc) :
    ‖Wl hNc z1 z2 ψ‖ = ‖ψ‖ := by
  simp only [Wl, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Lp.norm_toLp, eLpNorm_wfun hNc z1 z2 (Lp.stronglyMeasurable ψ).measurable, Lp.norm_def]

def W {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) : EnvironmentOperator Nc :=
  (Wl hNc z1 z2).mkContinuous 1 (fun ψ => by rw [norm_Wl, one_mul])

lemma norm_W {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) (ψ : Environment Nc) :
    ‖W hNc z1 z2 ψ‖ = ‖ψ‖ := norm_Wl hNc z1 z2 ψ

lemma W_spec {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) (ψ : Environment Nc) :
    (W hNc z1 z2 ψ : ℂ → ℂ) =ᵐ[noiseMeasure Nc] wfun Nc z1 z2 ψ :=
  MemLp.coeFn_toLp (memLp_wfun hNc z1 z2 ψ)

lemma W_action {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) :
    HasEnvironmentWeylAction Nc z1 z2 (W hNc z1 z2) := fun ψ => W_spec hNc z1 z2 ψ

lemma environmentWeyl_eq {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) :
    environmentWeyl Nc z1 z2 = W hNc z1 z2 := by
  have h : ∃ A, HasEnvironmentWeylAction Nc z1 z2 A := ⟨_, W_action hNc z1 z2⟩
  unfold environmentWeyl
  rw [dif_pos h]
  ext1 ψ
  refine Lp.ext ?_
  filter_upwards [Classical.choose_spec h ψ, W_spec hNc z1 z2 ψ] with x h1 h2
  rw [h1, h2]; rfl

lemma mult_ccr (Nc : ℝ) (z1 z2 w1 w2 x : ℂ) :
    mult Nc w1 w2 (x + z2) * mult Nc z1 z2 x =
      Complex.exp (Complex.I * ((environmentSymplecticForm z1 z2 w1 w2 / 2 : ℝ) : ℂ)) *
        mult Nc (z1 + w1) (z2 + w2) x := by
  unfold mult environmentSymplecticForm
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp only [Complex.add_re,
      Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat,
      Complex.im_ofNat] <;> ring

lemma W_ccr {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 w1 w2 : ℂ) :
    (W hNc z1 z2).comp (W hNc w1 w2) =
      Complex.exp (Complex.I * ((environmentSymplecticForm z1 z2 w1 w2 / 2 : ℝ) : ℂ)) •
        W hNc (z1 + w1) (z2 + w2) := by
  ext1 ψ
  refine Lp.ext ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
  filter_upwards [W_spec hNc z1 z2 (W hNc w1 w2 ψ),
    wfun_congr hNc z1 z2 (W_spec hNc w1 w2 ψ),
    Lp.coeFn_smul (Complex.exp (Complex.I * ((environmentSymplecticForm z1 z2 w1 w2 / 2 : ℝ) : ℂ)))
      (W hNc (z1 + w1) (z2 + w2) ψ), W_spec hNc (z1 + w1) (z2 + w2) ψ] with x h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, h4]
  simp only [wfun, smul_eq_mul]
  rw [mul_assoc, mult_ccr, add_assoc]
  ring

lemma W_zero {Nc : ℝ} (hNc : 0 < Nc) : W hNc 0 0 = 1 := by
  ext1 ψ
  refine Lp.ext ?_
  filter_upwards [W_spec hNc 0 0 ψ] with x h1
  rw [h1]
  simp [wfun, mult]

lemma W_inv {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) : W hNc z1 z2 * W hNc (-z1) (-z2) = 1 := by
  rw [ContinuousLinearMap.mul_def, W_ccr]
  simp [environmentSymplecticForm, W_zero]

lemma W_unitary {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) :
    W hNc z1 z2 ∈ unitary (EnvironmentOperator Nc) := by
  have h1 : star (W hNc z1 z2) * W hNc z1 z2 = 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.norm_map_iff_adjoint_comp_self]
    exact norm_W hNc z1 z2
  refine Unitary.mem_iff.2 ⟨h1, ?_⟩
  calc W hNc z1 z2 * star (W hNc z1 z2)
      = W hNc z1 z2 * star (W hNc z1 z2) * (W hNc z1 z2 * W hNc (-z1) (-z2)) := by
        rw [W_inv, mul_one]
    _ = W hNc z1 z2 * (star (W hNc z1 z2) * W hNc z1 z2) * W hNc (-z1) (-z2) := by
        simp only [mul_assoc]
    _ = 1 := by rw [h1, mul_one, W_inv]

lemma norm_mult_le {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 x : ℂ) :
    ‖mult Nc z1 z2 x‖ ≤ Real.exp (‖z2‖ * (‖x‖ + ‖z2‖) / Nc) := by
  rw [mult, Complex.norm_exp, Real.exp_le_exp]
  have : (Complex.I * ((2 * (star z1 * (x + z2 / 2)).re : ℝ) : ℂ) -
      (((star z2 * (x + z2 / 2)).re / Nc : ℝ) : ℂ)).re = -((star z2 * (x + z2 / 2)).re / Nc) := by
    simp
  rw [this, ← neg_div]
  apply div_le_div_of_nonneg_right _ hNc.le
  have h1 : -(star z2 * (x + z2 / 2)).re ≤ ‖star z2 * (x + z2 / 2)‖ := by
    have := Complex.re_le_norm (-(star z2 * (x + z2 / 2)))
    rwa [Complex.neg_re, norm_neg] at this
  refine h1.trans ?_
  rw [norm_mul, norm_star]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, Complex.norm_two]
  linarith [norm_nonneg z2]

lemma wfun_bound {Nc : ℝ} (hNc : 0 < Nc) {g : ℂ → ℂ} {Cg R S : ℝ} (hCg : ∀ y, ‖g y‖ ≤ Cg)
    (hR : ∀ y, g y ≠ 0 → ‖y‖ ≤ R) (z1 z2 x : ℂ) (hz2 : ‖z2‖ ≤ S) :
    ‖wfun Nc z1 z2 g x‖ ≤ Cg * Real.exp (S * (R + 2 * S) / Nc) := by
  have hS : 0 ≤ S := (norm_nonneg _).trans hz2
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
  by_cases hx : g (x + z2) = 0
  · simp only [wfun, hx, zero_mul, norm_zero]; positivity
  have hxR := hR _ hx
  have hxn : ‖x‖ ≤ R + S := by
    have := norm_sub_le (x + z2) z2
    simp only [add_sub_cancel_right] at this
    linarith
  simp only [wfun, norm_mul]
  apply mul_le_mul (hCg _) _ (norm_nonneg _) hCg0
  refine (norm_mult_le hNc z1 z2 x).trans ?_
  rw [Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ hNc.le
  apply mul_le_mul hz2 (by linarith) (by positivity) hS

lemma W_cont_compact {Nc : ℝ} (hNc : 0 < Nc) {g : ℂ → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hmem : MemLp g 2 (noiseMeasure Nc)) :
    Continuous (fun z : ℂ × ℂ => W hNc z.1 z.2 (hmem.toLp g)) := by
  have : Fact (0 < Nc) := ⟨hNc⟩
  set gL : Environment Nc := hmem.toLp g
  obtain ⟨Cg, hCg⟩ := hg.bounded_above_of_compact_support hgc
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hgc.isCompact.isBounded
  have hR' : ∀ y, g y ≠ 0 → ‖y‖ ≤ R := fun y hy => hR y (subset_tsupport g hy)
  rw [continuous_iff_continuousAt]
  intro a
  -- continuity of the inner product
  have hinner : ContinuousAt (fun z : ℂ × ℂ =>
      inner (𝕜 := ℂ) (W hNc a.1 a.2 gL) (W hNc z.1 z.2 gL)) a := by
    have heq : (fun z : ℂ × ℂ => inner (𝕜 := ℂ) (W hNc a.1 a.2 gL) (W hNc z.1 z.2 gL)) =
        fun z => ∫ x, star ((W hNc a.1 a.2 gL : ℂ → ℂ) x) * wfun Nc z.1 z.2 g x
          ∂noiseMeasure Nc := by
      funext z
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [W_spec hNc z.1 z.2 gL,
        wfun_congr hNc z.1 z.2 (MemLp.coeFn_toLp hmem)] with x h1 h2
      rw [RCLike.inner_apply', h1, h2]; rfl
    rw [heq]
    set S := ‖a.2‖ + 1
    set C := Cg * Real.exp (S * (R + 2 * S) / Nc)
    apply continuousAt_of_dominated (bound := fun x => ‖(W hNc a.1 a.2 gL : ℂ → ℂ) x‖ * C)
    · exact Eventually.of_forall fun z => ((Lp.stronglyMeasurable _).star.mul
        ((hg.comp (continuous_id.add continuous_const)).mul
          (continuous_mult Nc _ _)).stronglyMeasurable).aestronglyMeasurable
    · have hball : ∀ᶠ z in 𝓝 a, dist z a < 1 := Metric.ball_mem_nhds a one_pos
      filter_upwards [hball] with z hz
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul, norm_star]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply wfun_bound hNc hCg hR'
      have h2 : dist z.2 a.2 < 1 := lt_of_le_of_lt ((le_max_right _ _).trans_eq Prod.dist_eq.symm) hz
      rw [dist_eq_norm] at h2
      have := norm_le_insert' z.2 a.2
      linarith [norm_sub_norm_le z.2 a.2]
    · exact ((Lp.memLp (W hNc a.1 a.2 gL)).integrable one_le_two).norm.mul_const C
    · refine Eventually.of_forall fun x => ?_
      apply Continuous.continuousAt
      apply continuous_const.mul
      simp only [wfun]
      apply (hg.comp (continuous_const.add continuous_snd)).mul
      unfold mult; fun_prop
  have hre : ContinuousAt (fun z : ℂ × ℂ =>
      RCLike.re (inner (𝕜 := ℂ) (W hNc a.1 a.2 gL) (W hNc z.1 z.2 gL))) a :=
    Complex.continuous_re.continuousAt.comp hinner
  have hsq : Tendsto (fun z : ℂ × ℂ => ‖W hNc a.1 a.2 gL - W hNc z.1 z.2 gL‖ ^ 2) (𝓝 a) (𝓝 0) := by
    have h0 : (0 : ℝ) = ‖gL‖ ^ 2 - 2 * RCLike.re (inner (𝕜 := ℂ) (W hNc a.1 a.2 gL)
        (W hNc a.1 a.2 gL)) + ‖gL‖ ^ 2 := by
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), norm_W]; ring
    rw [h0]
    have : (fun z : ℂ × ℂ => ‖W hNc a.1 a.2 gL - W hNc z.1 z.2 gL‖ ^ 2) = fun z =>
        ‖gL‖ ^ 2 - 2 * RCLike.re (inner (𝕜 := ℂ) (W hNc a.1 a.2 gL) (W hNc z.1 z.2 gL)) +
          ‖gL‖ ^ 2 := by
      funext z; rw [norm_sub_sq (𝕜 := ℂ), norm_W, norm_W]
    rw [this]
    exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hre.tendsto)).add tendsto_const_nhds)
  show Tendsto _ _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have : (fun z : ℂ × ℂ => ‖W hNc z.1 z.2 gL - W hNc a.1 a.2 gL‖) = fun z =>
      Real.sqrt (‖W hNc a.1 a.2 gL - W hNc z.1 z.2 gL‖ ^ 2) := by
    funext z; rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
  rw [this, ← Real.sqrt_zero]
  exact (Real.continuous_sqrt.tendsto 0).comp hsq

lemma W_cont {Nc : ℝ} (hNc : 0 < Nc) (ψ : Environment Nc) :
    Continuous (fun z : ℂ × ℂ => W hNc z.1 z.2 ψ) := by
  have : Fact (0 < Nc) := ⟨hNc⟩
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨g, hgc, hgle, hg, hmem⟩ := (Lp.memLp ψ).exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ε := ENNReal.ofReal (ε / 2)) (by simp; linarith)
  refine ⟨fun z : ℂ × ℂ => W hNc z.1 z.2 (hmem.toLp g), W_cont_compact hNc hg hgc hmem, ?_⟩
  intro z
  apply hεu
  rw [dist_eq_norm, ← map_sub, norm_W, Lp.norm_def]
  have h1 : eLpNorm (⇑(ψ - hmem.toLp g)) 2 (noiseMeasure Nc) = eLpNorm (⇑ψ - g) 2 (noiseMeasure Nc) := by
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub ψ (hmem.toLp g), MemLp.coeFn_toLp hmem] with x h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply]
  rw [h1]
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgle
  rw [ENNReal.toReal_ofReal (by linarith)] at h2
  linarith

lemma vac_spec {Nc : ℝ} (hNc : 0 < Nc) :
    ∀ᵐ z ∂noiseMeasure Nc, environmentVacuum Nc z = 1 := by
  have : Fact (0 < Nc) := ⟨hNc⟩
  have hex : ∃ ψ : Environment Nc, ∀ᵐ z ∂noiseMeasure Nc, ψ z = 1 :=
    ⟨(memLp_const (1 : ℂ)).toLp _, MemLp.coeFn_toLp _⟩
  unfold environmentVacuum
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma integral_mult {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) :
    ∫ x, mult Nc z1 z2 x ∂noiseMeasure Nc =
      Complex.exp (((-Nc * Complex.normSq z1 - Complex.normSq z2 / (4 * Nc) : ℝ) : ℂ)) := by
  rw [noiseMeasure, integral_withDensity_eq_integral_toReal_smul (measurable_noiseDensity Nc)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top), ← gauss_integral hNc z1 z2]
  congr 1
  funext x
  show (ENNReal.ofReal (rho Nc x)).toReal • _ = _
  rw [ENNReal.toReal_ofReal (rho_nonneg hNc x), Complex.real_smul]

lemma charfun {Nc : ℝ} (hNc : 0 < Nc) (z1 z2 : ℂ) :
    inner (𝕜 := ℂ) (environmentVacuum Nc)
        (environmentWeyl Nc z1 z2 (environmentVacuum Nc)) =
      Complex.exp (((-Nc * Complex.normSq z1 - Complex.normSq z2 / (4 * Nc) : ℝ) : ℂ)) := by
  rw [environmentWeyl_eq hNc, L2.inner_def, ← integral_mult hNc z1 z2]
  apply integral_congr_ae
  have h3 := (qmp hNc z2).ae_eq_comp (vac_spec hNc)
  filter_upwards [vac_spec hNc, W_spec hNc z1 z2 (environmentVacuum Nc), h3] with x h1 h2 h3
  rw [RCLike.inner_apply', h1, h2]
  simp only [Function.comp, Pi.one_apply] at h3
  simp [wfun, h3]

theorem main (Nc : ℝ) (hNc : 0 < Nc) :
    noiseMeasure Nc Set.univ = 1 ∧
    EnvironmentWeylRealized Nc ∧
    (∀ᵐ z ∂noiseMeasure Nc, environmentVacuum Nc z = 1) ∧
    ‖environmentVacuum Nc‖ = 1 ∧
    (∀ z1 z2 : ℂ,
      inner (𝕜 := ℂ) (environmentVacuum Nc)
        (environmentWeyl Nc z1 z2 (environmentVacuum Nc)) =
      Complex.exp (((-Nc * Complex.normSq z1 - Complex.normSq z2 / (4 * Nc) : ℝ) : ℂ))) ∧
    HasEnvironmentGaussianCovariance Nc (environmentVacuum Nc)
      (environmentCovariance Nc) := by
  refine ⟨noiseMeasure_univ hNc, ⟨?_, ?_, ?_⟩, vac_spec hNc, ?_, charfun hNc, ?_⟩
  · intro z1 z2
    rw [environmentWeyl_eq hNc]
    exact ⟨W_action hNc z1 z2, W_unitary hNc z1 z2⟩
  · intro z1 z2 w1 w2
    simp only [environmentWeyl_eq hNc]
    exact W_ccr hNc z1 z2 w1 w2
  · intro ψ
    simp only [environmentWeyl_eq hNc]
    exact W_cont hNc ψ
  · have h := charfun hNc 0 0
    rw [environmentWeyl_eq hNc, W_zero] at h
    simp only [ContinuousLinearMap.one_apply, Complex.normSq_zero, mul_zero, zero_div,
      sub_zero, Complex.ofReal_zero, Complex.exp_zero, inner_self_eq_norm_sq_to_K] at h
    have h' : (‖environmentVacuum Nc‖ : ℂ) ^ 2 = 1 := by simpa using h
    have h'' : ‖environmentVacuum Nc‖ ^ 2 = 1 := by exact_mod_cast h'
    nlinarith [norm_nonneg (environmentVacuum Nc)]
  · intro r
    rw [charfun hNc]
    congr 2
    simp only [complexCoordinate, environmentCovariance, Fin.sum_univ_four, Matrix.diagonal_apply]
    simp [Complex.normSq_div, Complex.normSq_apply]
    field_simp
    ring

end P07Sol

open QAlgorithms.Papers.Independent.Frontier30.P07 in
theorem solution (Nc : ℝ) (hNc : 0 < Nc) :
    noiseMeasure Nc Set.univ = 1 ∧
    EnvironmentWeylRealized Nc ∧
    (∀ᵐ z ∂noiseMeasure Nc, environmentVacuum Nc z = 1) ∧
    ‖environmentVacuum Nc‖ = 1 ∧
    (∀ z1 z2 : ℂ,
      inner (𝕜 := ℂ) (environmentVacuum Nc)
        (environmentWeyl Nc z1 z2 (environmentVacuum Nc)) =
      Complex.exp (((-Nc * Complex.normSq z1 - Complex.normSq z2 / (4 * Nc) : ℝ) : ℂ))) ∧
    HasEnvironmentGaussianCovariance Nc (environmentVacuum Nc)
      (environmentCovariance Nc) :=
  P07Sol.main Nc hNc

end
