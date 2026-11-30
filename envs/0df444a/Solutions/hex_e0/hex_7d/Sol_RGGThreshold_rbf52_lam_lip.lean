-- Prove2me | solution 1 for RGGThreshold.rbf52_lam_lip
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:16:10.660664+00:00
-- url     : https://prove2.me/submissions/e31c135b-2e30-4cc4-8c71-4332b018efcf

import Mathlib
import Definitions.hex_e4.hex_a9.Def_RGGThreshold_gaussCDF



open MeasureTheory ProbabilityTheory Set Filter Topology RGGThreshold

namespace RBF52lip

lemma pdf_eq (x : ℝ) : gaussPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussPDF, gaussianPDFReal_def]

lemma pdf_pos (x : ℝ) : 0 < gaussPDF x := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma pdf_cont : Continuous gaussPDF := by
  have : gaussPDF = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext pdf_eq
  rw [this]; fun_prop

lemma hasDerivAt_pdf (x : ℝ) : HasDerivAt gaussPDF (-x * gaussPDF x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x :=
    (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by norm_num; ring)
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [pdf_eq]
  have e : gaussPDF = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext pdf_eq
  rw [e]
  exact h2.congr_deriv (by ring)

lemma integrable_pow_pdf (k : ℕ) : Integrable (fun x => x ^ k * gaussPDF x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (k : ℝ))
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have h2 := h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [pdf_eq, Real.rpow_natCast, show (-(1 / 2 : ℝ)) * x ^ 2 = -x ^ 2 / 2 by ring]
  ring

lemma integrable_pdf : Integrable gaussPDF :=
  (integrable_pow_pdf 0).congr (Eventually.of_forall fun x => by simp)

lemma hd_sq (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

lemma hd_cube (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
  simpa using hasDerivAt_pow 3 x

lemma cdf_eq_integral (t : ℝ) : gaussCDF t = ∫ x in Iic t, gaussPDF x := by
  rw [gaussCDF, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal]
  · rfl
  · exact setIntegral_nonneg measurableSet_Iic fun x _ => (pdf_pos x).le

lemma hasDerivAt_cdf (t : ℝ) : HasDerivAt gaussCDF (gaussPDF t) t := by
  have hfun : gaussCDF = fun x => gaussCDF 0 + ∫ y in (0 : ℝ)..x, gaussPDF y := by
    funext x
    rw [← intervalIntegral.integral_Iic_sub_Iic integrable_pdf.integrableOn
      integrable_pdf.integrableOn, cdf_eq_integral, cdf_eq_integral]
    ring
  rw [hfun]
  exact ((pdf_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _

lemma cdf_pos (t : ℝ) : 0 < gaussCDF t := by
  rw [cdf_eq_integral, integral_pos_iff_support_of_nonneg (fun x => (pdf_pos x).le)
    integrable_pdf.integrableOn]
  have : Function.support gaussPDF = univ := by
    ext x; simp [(pdf_pos x).ne']
  rw [this, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Iic]
  exact ENNReal.zero_lt_top

lemma cdf_le_one' (t : ℝ) : gaussCDF t ≤ 1 := cdf_le_one _ _

lemma tendsto_pow_exp_atBot (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-x ^ 2 / 2)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => |x| ^ k * Real.exp (-|x|)) atBot (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_abs_atBot_atTop
  have h2 : Tendsto (fun x : ℝ => Real.exp (1 / 2) * (|x| ^ k * Real.exp (-|x|))) atBot (𝓝 0) := by
    simpa using h1.const_mul (Real.exp (1 / 2))
  refine squeeze_zero_norm (fun x => ?_) h2
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have : Real.exp (-x ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-|x|) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2
    have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [sq_nonneg (|x| - 1)]
  calc |x| ^ k * Real.exp (-x ^ 2 / 2) ≤ |x| ^ k * (Real.exp (1 / 2) * Real.exp (-|x|)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

lemma tendsto_pow_pdf_atBot (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * gaussPDF x) atBot (𝓝 0) := by
  have := (tendsto_pow_exp_atBot k).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simp only [mul_zero] at this
  refine this.congr fun x => ?_
  rw [pdf_eq]; ring

lemma tendsto_pdf_atBot : Tendsto gaussPDF atBot (𝓝 0) := by
  simpa using tendsto_pow_pdf_atBot 0

lemma tendsto_cdf_atBot' : Tendsto gaussCDF atBot (𝓝 0) := tendsto_cdf_atBot _

lemma mom1 (t : ℝ) : ∫ x in Iic t, x * gaussPDF x = -gaussPDF t := by
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => -gaussPDF x)
    (f' := fun x => x * gaussPDF x) (a := t) (m := 0)
    (pdf_cont.neg.continuousAt.continuousWithinAt)
    (fun x _ => ((hasDerivAt_pdf x).neg).congr_deriv (by ring))
    (by simpa using (integrable_pow_pdf 1).integrableOn)
    (by simpa using tendsto_pdf_atBot.neg)
  simpa using this

lemma mom2 (t : ℝ) : ∫ x in Iic t, x ^ 2 * gaussPDF x = gaussCDF t - t * gaussPDF t := by
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => gaussCDF x - x * gaussPDF x)
    (f' := fun x => x ^ 2 * gaussPDF x) (a := t) (m := 0)
    (((hasDerivAt_cdf t).continuousAt.sub (continuous_id.mul pdf_cont).continuousAt).continuousWithinAt)
    (fun x _ => ((hasDerivAt_cdf x).sub ((hasDerivAt_id' x).mul (hasDerivAt_pdf x))).congr_deriv
      (by ring))
    ((integrable_pow_pdf 2).integrableOn)
    (by
      have := tendsto_cdf_atBot'.sub (by simpa using tendsto_pow_pdf_atBot 1)
      simpa using this)
  simpa using this

lemma mom3 (t : ℝ) : ∫ x in Iic t, x ^ 3 * gaussPDF x = -((t ^ 2 + 2) * gaussPDF t) := by
  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => -((x ^ 2 + 2) * gaussPDF x))
    (f' := fun x => x ^ 3 * gaussPDF x) (a := t) (m := 0)
    ((((continuous_pow 2).add continuous_const).mul pdf_cont).neg.continuousAt.continuousWithinAt)
    (fun x _ => ((((hd_sq x).add_const 2).mul (hasDerivAt_pdf x)).neg).congr_deriv (by ring))
    ((integrable_pow_pdf 3).integrableOn)
    (by
      have h := ((tendsto_pow_pdf_atBot 2).add ((tendsto_pdf_atBot).const_mul 2)).neg
      simp only [add_zero, mul_zero, neg_zero] at h
      refine h.congr fun x => ?_
      ring)
  simpa using this

lemma int_comb (t c0 c1 c2 c3 : ℝ) :
    ∫ x in Iic t, (c0 * gaussPDF x + c1 * (x * gaussPDF x) + c2 * (x ^ 2 * gaussPDF x) +
      c3 * (x ^ 3 * gaussPDF x)) =
    c0 * gaussCDF t + c1 * (-gaussPDF t) + c2 * (gaussCDF t - t * gaussPDF t) +
      c3 * (-((t ^ 2 + 2) * gaussPDF t)) := by
  have i0 := (integrable_pdf.integrableOn (s := Iic t)).const_mul c0
  have i1 := ((integrable_pow_pdf 1).integrableOn (s := Iic t)).const_mul c1
  have i2 := ((integrable_pow_pdf 2).integrableOn (s := Iic t)).const_mul c2
  have i3 := ((integrable_pow_pdf 3).integrableOn (s := Iic t)).const_mul c3
  simp only [pow_one] at i1
  rw [integral_add (f := fun x => c0 * gaussPDF x + c1 * (x * gaussPDF x) + c2 * (x ^ 2 * gaussPDF x))
      (g := fun x => c3 * (x ^ 3 * gaussPDF x)) ((i0.add i1).add i2) i3,
    integral_add (f := fun x => c0 * gaussPDF x + c1 * (x * gaussPDF x))
      (g := fun x => c2 * (x ^ 2 * gaussPDF x)) (i0.add i1) i2,
    integral_add (f := fun x => c0 * gaussPDF x) (g := fun x => c1 * (x * gaussPDF x)) i0 i1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    ← cdf_eq_integral, mom1, mom2, mom3]

lemma int_nonneg_poly (t : ℝ) (g : ℝ → ℝ) (c0 c1 c2 c3 : ℝ)
    (hg : ∀ x, g x = c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) (hpos : ∀ x ≤ t, 0 ≤ g x) :
    0 ≤ c0 * gaussCDF t + c1 * (-gaussPDF t) + c2 * (gaussCDF t - t * gaussPDF t) +
      c3 * (-((t ^ 2 + 2) * gaussPDF t)) := by
  rw [← int_comb]
  apply setIntegral_nonneg measurableSet_Iic
  intro x hx
  have := mul_nonneg (hpos x hx) (pdf_pos x).le
  rw [hg] at this
  linarith [this]

/-- `t Φ(t) + φ(t) ≥ 0`. -/
lemma w_aux (t : ℝ) : 0 ≤ t * gaussCDF t + gaussPDF t := by
  have := int_nonneg_poly t (fun x => t - x) t (-1) 0 0 (fun x => by ring)
    (fun x hx => by show 0 ≤ t - x; linarith)
  linarith

/-- variance of the truncated normal is nonnegative -/
lemma var_aux (t : ℝ) (m : ℝ) :
    0 ≤ m ^ 2 * gaussCDF t + 2 * m * (-gaussPDF t) + (gaussCDF t - t * gaussPDF t) := by
  have := int_nonneg_poly t (fun x => (x + m) ^ 2) (m ^ 2) (2 * m) 1 0 (fun x => by ring)
    (fun x _ => sq_nonneg _)
  linarith

lemma mills_aux (t : ℝ) : 0 ≤ (t ^ 3 + 3 * t) * gaussCDF t + (t ^ 2 + 2) * gaussPDF t := by
  have := int_nonneg_poly t (fun x => (t - x) ^ 3) (t ^ 3) (-3 * t ^ 2) (3 * t) (-1)
    (fun x => by ring) (fun x hx => by show 0 ≤ (t - x) ^ 3; exact pow_nonneg (by linarith) 3)
  linarith

lemma lam_def (t : ℝ) : millsLam t = gaussPDF t / gaussCDF t := rfl

lemma lam_pos (t : ℝ) : 0 < millsLam t := div_pos (pdf_pos t) (cdf_pos t)

lemma w_nonneg (t : ℝ) : 0 ≤ t + millsLam t := by
  have h := w_aux t
  have hc := cdf_pos t
  rw [lam_def]
  have : t + gaussPDF t / gaussCDF t = (t * gaussCDF t + gaussPDF t) / gaussCDF t := by
    field_simp
  rw [this]; positivity

lemma uw_le_one (t : ℝ) : millsLam t * (t + millsLam t) ≤ 1 := by
  have hc := cdf_pos t
  have h := var_aux t (millsLam t)
  rw [lam_def] at h ⊢
  set Φ := gaussCDF t; set φ := gaussPDF t
  have key : φ / Φ * (t + φ / Φ) = (t * φ * Φ + φ ^ 2) / Φ ^ 2 := by field_simp
  rw [key, div_le_one (by positivity)]
  have h2 : (φ / Φ) ^ 2 * Φ = φ ^ 2 / Φ := by field_simp
  have h3 : 2 * (φ / Φ) * (-φ) = -(2 * (φ ^ 2 / Φ)) := by ring
  rw [h2, h3] at h
  have h4 : 0 ≤ (Φ - t * φ - φ ^ 2 / Φ) * Φ := mul_nonneg (by linarith) hc.le
  have h5 : (Φ - t * φ - φ ^ 2 / Φ) * Φ = Φ ^ 2 - t * φ * Φ - φ ^ 2 := by field_simp
  nlinarith


lemma hasDerivAt_lam (t : ℝ) :
    HasDerivAt millsLam (-(millsLam t) * (t + millsLam t)) t := by
  have h := (hasDerivAt_pdf t).div (hasDerivAt_cdf t) (cdf_pos t).ne'
  have hc := (cdf_pos t).ne'
  have h' : HasDerivAt (fun x => gaussPDF x / gaussCDF x) _ t := h
  exact h'.congr_deriv (by rw [lam_def]; field_simp; ring)

lemma lam_antitone : Antitone millsLam := by
  apply antitone_of_deriv_nonpos (fun x => (hasDerivAt_lam x).differentiableAt)
  intro x
  rw [(hasDerivAt_lam x).deriv]
  have := w_nonneg x; have := lam_pos x
  nlinarith

lemma lam0_le_one : millsLam 0 ≤ 1 := by
  have h := uw_le_one 0
  have hp := lam_pos 0
  simp only [zero_add] at h
  nlinarith

lemma pdf0 : gaussPDF 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by simp [pdf_eq]

lemma pdf0_ge : 1 / 3 ≤ gaussPDF 0 := by
  rw [pdf0]
  have hs : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [Real.pi_lt_d2]
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [one_div]; exact inv_anti₀ hpos hs

lemma lam0_ge : 1 / 3 ≤ millsLam 0 := by
  rw [lam_def]
  have h1 := cdf_le_one' 0; have h2 := cdf_pos 0
  calc 1 / 3 ≤ gaussPDF 0 := pdf0_ge
    _ ≤ gaussPDF 0 / gaussCDF 0 := by
      rw [le_div_iff₀ h2]; nlinarith [pdf_pos 0]


/-- `λ` is 1-Lipschitz and non-increasing. -/
lemma lam_lip (x y : ℝ) (h : x ≤ y) : 0 ≤ millsLam x - millsLam y ∧ millsLam x - millsLam y ≤ y - x := by
  constructor
  · linarith [lam_antitone h]
  · have hm : Monotone (fun s => millsLam s + s) := by
      apply monotone_of_deriv_nonneg (fun s => ((hasDerivAt_lam s).add (hasDerivAt_id s)).differentiableAt)
      intro s
      rw [((hasDerivAt_lam s).add (hasDerivAt_id s)).deriv]
      have := uw_le_one s; have := w_nonneg s; have := lam_pos s
      nlinarith
    have := hm h
    simp only at this; linarith

lemma lam_abs_lip (x y : ℝ) : |millsLam x - millsLam y| ≤ |x - y| := by
  rcases le_total x y with h | h
  · obtain ⟨h1, h2⟩ := lam_lip x y h
    rw [abs_of_nonneg h1, abs_of_nonpos (by linarith)]; linarith
  · obtain ⟨h1, h2⟩ := lam_lip y x h
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith

end RBF52lip

theorem solution (x y : ℝ) : |RGGThreshold.millsLam x - RGGThreshold.millsLam y| ≤ |x - y| :=
  RBF52lip.lam_abs_lip x y
