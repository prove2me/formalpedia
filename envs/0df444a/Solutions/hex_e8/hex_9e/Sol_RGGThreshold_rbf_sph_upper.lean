-- Prove2me | solution 1 for RGGThreshold.rbf_sph_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:56:00.530494+00:00
-- url     : https://prove2.me/submissions/98fb5c11-1562-4e16-92cf-fd57a74c4011

import Mathlib
import Definitions.hex_e4.hex_a9.Def_RGGThreshold_gaussCDF

import Theorems.hex_03.hex_1a.Thm_RGGThreshold_rbf_sphCDF_eq

open MeasureTheory ProbabilityTheory Set Filter Topology RGGThreshold

namespace RBFup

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

lemma mom4 (t : ℝ) :
    ∫ x in Iic t, x ^ 4 * gaussPDF x = 3 * gaussCDF t - (t ^ 3 + 3 * t) * gaussPDF t := by
  have := integral_Iic_of_hasDerivAt_of_tendsto
    (f := fun x => 3 * gaussCDF x - (x ^ 3 + 3 * x) * gaussPDF x)
    (f' := fun x => x ^ 4 * gaussPDF x) (a := t) (m := 0)
    ((((hasDerivAt_cdf t).continuousAt.const_mul 3).sub
      ((((continuous_pow 3).add (continuous_const.mul continuous_id)).mul pdf_cont).continuousAt)).continuousWithinAt)
    (fun x _ => (((hasDerivAt_cdf x).const_mul 3).sub
      (((hd_cube x).add ((hasDerivAt_id' x).const_mul 3)).mul (hasDerivAt_pdf x))).congr_deriv
        (by simp only [Pi.add_apply]; ring))
    ((integrable_pow_pdf 4).integrableOn)
    (by
      have h := (tendsto_cdf_atBot'.const_mul 3).sub
        ((tendsto_pow_pdf_atBot 3).add ((tendsto_pow_pdf_atBot 1).const_mul 3))
      simp only [mul_zero, add_zero, sub_zero] at h
      refine h.congr fun x => ?_
      ring)
  simpa using this

lemma gamma_upper (α : ℝ) (hα : 0 < α) :
    Real.Gamma (α + 1 / 2) ≤ Real.Gamma α * Real.sqrt α := by
  have hG := Real.Gamma_pos_of_pos hα
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := α) (t := α + 1)
    (a := 1 / 2) (b := 1 / 2) hα (by linarith) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1 / 2 * α + 1 / 2 * (α + 1) = α + 1 / 2 by ring, Real.Gamma_add_one hα.ne',
    Real.mul_rpow hα.le hG.le] at h
  have e : Real.Gamma α ^ (1 / 2 : ℝ) * Real.Gamma α ^ (1 / 2 : ℝ) = Real.Gamma α := by
    rw [← Real.rpow_add hG]; norm_num
  rw [Real.sqrt_eq_rpow]
  calc _ ≤ _ := h
    _ = Real.Gamma α ^ (1 / 2 : ℝ) * Real.Gamma α ^ (1 / 2 : ℝ) * α ^ (1 / 2 : ℝ) := by ring
    _ = _ := by rw [e]

lemma gamma_lower (α : ℝ) (hα : 0 < α) :
    α * Real.Gamma α ≤ Real.Gamma (α + 1 / 2) * Real.sqrt (α + 1 / 2) := by
  have hp : 0 < α + 1 / 2 := by linarith
  have hG := Real.Gamma_pos_of_pos hp
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := α + 1 / 2) (t := α + 1 / 2 + 1)
    (a := 1 / 2) (b := 1 / 2) hp (by linarith) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1 / 2 * (α + 1 / 2) + 1 / 2 * (α + 1 / 2 + 1) = α + 1 by ring, Real.Gamma_add_one hα.ne',
    Real.Gamma_add_one hp.ne', Real.mul_rpow hp.le hG.le] at h
  have e : Real.Gamma (α + 1 / 2) ^ (1 / 2 : ℝ) * Real.Gamma (α + 1 / 2) ^ (1 / 2 : ℝ) =
      Real.Gamma (α + 1 / 2) := by
    rw [← Real.rpow_add hG]; norm_num
  rw [Real.sqrt_eq_rpow]
  calc _ ≤ _ := h
    _ = Real.Gamma (α + 1 / 2) ^ (1 / 2 : ℝ) * Real.Gamma (α + 1 / 2) ^ (1 / 2 : ℝ) *
        (α + 1 / 2) ^ (1 / 2 : ℝ) := by ring
    _ = _ := by rw [e]

/-- the normalising constant of `ψ_k` times `√(2π)` lies in `[1 - 1/k, 1]` -/
lemma K_bounds (k : ℕ) (hk : 3 ≤ k) :
    1 - 1 / (k : ℝ) ≤ Real.Gamma ((k : ℝ) / 2) /
        (Real.sqrt ((k : ℝ) * Real.pi) * Real.Gamma (((k : ℝ) - 1) / 2)) * Real.sqrt (2 * Real.pi) ∧
    Real.Gamma ((k : ℝ) / 2) /
        (Real.sqrt ((k : ℝ) * Real.pi) * Real.Gamma (((k : ℝ) - 1) / 2)) * Real.sqrt (2 * Real.pi) ≤ 1 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set α : ℝ := ((k : ℝ) - 1) / 2 with hα
  have hα0 : 0 < α := by rw [hα]; linarith
  have e1 : α + 1 / 2 = (k : ℝ) / 2 := by rw [hα]; ring
  have hGa := Real.Gamma_pos_of_pos hα0
  have hGk := Real.Gamma_pos_of_pos (show (0 : ℝ) < k / 2 by linarith)
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsk2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by linarith)
  have hs22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hK : Real.Gamma ((k : ℝ) / 2) / (Real.sqrt ((k : ℝ) * Real.pi) * Real.Gamma α) *
      Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.Gamma ((k : ℝ) / 2) / (Real.sqrt k * Real.Gamma α) := by
    rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by norm_num)]
    field_simp
  rw [hK]
  have hU := gamma_upper α hα0
  have hL := gamma_lower α hα0
  rw [e1] at hU hL
  have hsa : Real.sqrt α * Real.sqrt 2 ≤ Real.sqrt k := by
    rw [← Real.sqrt_mul hα0.le]; apply Real.sqrt_le_sqrt; rw [hα]; linarith
  have hsk2' : Real.sqrt ((k : ℝ) / 2) * Real.sqrt 2 = Real.sqrt k := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  constructor
  · rw [le_div_iff₀ (by positivity)]
    -- (1 - 1/k) √k Γα ≤ √2 Γ(k/2)
    have h1 : α * Real.Gamma α * Real.sqrt 2 ≤ Real.Gamma ((k : ℝ) / 2) * Real.sqrt k := by
      rw [← hsk2']; nlinarith
    have h2 : (1 - 1 / (k : ℝ)) * (Real.sqrt k * Real.Gamma α) * Real.sqrt k =
        2 * α * Real.Gamma α := by
      rw [hα]; field_simp; rw [hsk2]; ring
    have h3 : (1 - 1 / (k : ℝ)) * (Real.sqrt k * Real.Gamma α) * Real.sqrt k ≤
        Real.sqrt 2 * Real.Gamma ((k : ℝ) / 2) * Real.sqrt k := by
      rw [h2]
      have := mul_le_mul_of_nonneg_left h1 hs2.le
      have e : Real.sqrt 2 * (α * Real.Gamma α * Real.sqrt 2) = 2 * α * Real.Gamma α := by
        rw [show Real.sqrt 2 * (α * Real.Gamma α * Real.sqrt 2) = α * Real.Gamma α * Real.sqrt 2 ^ 2 by ring,
          hs22]; ring
      linarith
    exact le_of_mul_le_mul_right h3 hsk
  · rw [div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hsa hGa.le]

lemma exp_le_eight : Real.exp 2 < 8 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos 1]

lemma exp_le_one_add (y : ℝ) (hy : 0 ≤ y) (hy2 : y ≤ 2) : Real.exp y ≤ 1 + 8 * y := by
  have h1 := Real.add_one_le_exp (-y)
  have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp y ≤ Real.exp 2 := Real.exp_le_exp.2 hy2
  have h4 := exp_le_eight
  have h5 : Real.exp y - y * Real.exp y ≤ 1 := by nlinarith [Real.exp_pos y]
  nlinarith

lemma log_lower (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : -(x + x ^ 2) ≤ Real.log (1 - x) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have hy : 0 ≤ x + x ^ 2 := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hy
  have h2 : Real.exp (-(x + x ^ 2)) * Real.exp (x + x ^ 2) = 1 := by rw [← Real.exp_add]; simp
  have hpoly : 1 ≤ (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) := by
    nlinarith [mul_nonneg hx0 hx0, mul_nonneg (mul_nonneg hx0 hx0) hx0,
      mul_nonneg (mul_nonneg hx0 hx0) (mul_nonneg hx0 hx0)]
  have h3 : 1 ≤ (1 - x) * Real.exp (x + x ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hq (by linarith))
  nlinarith [Real.exp_pos (-(x + x ^ 2)), Real.exp_pos (x + x ^ 2)]

lemma t2_le (t : ℝ) : t ^ 2 ≤ 1 + t ^ 4 := by nlinarith [sq_nonneg (t ^ 2 - 1)]

lemma psi_repr (k : ℕ) (t : ℝ) (hx1 : t ^ 2 / k < 1) :
    Real.Gamma ((k : ℝ) / 2) / (Real.sqrt ((k : ℝ) * Real.pi) * Real.Gamma (((k : ℝ) - 1) / 2)) *
      (1 - t ^ 2 / k) ^ (((k : ℝ) - 3) / 2) =
    (Real.Gamma ((k : ℝ) / 2) / (Real.sqrt ((k : ℝ) * Real.pi) * Real.Gamma (((k : ℝ) - 1) / 2)) *
      Real.sqrt (2 * Real.pi)) * gaussPDF t *
      Real.exp (t ^ 2 / 2 + Real.log (1 - t ^ 2 / k) * (((k : ℝ) - 3) / 2)) := by
  generalize Real.Gamma ((k : ℝ) / 2) / (Real.sqrt ((k : ℝ) * Real.pi) *
    Real.Gamma (((k : ℝ) - 1) / 2)) = c
  generalize hL : Real.log (1 - t ^ 2 / k) * (((k : ℝ) - 3) / 2) = L
  rw [Real.rpow_def_of_pos (by linarith), hL, pdf_eq, Real.exp_add]
  have this : Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hs2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hinv : Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹ = 1 := mul_inv_cancel₀ hs2.ne'
  linear_combination (-(c * Real.exp L * (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹))) * this -
    (c * Real.exp L) * hinv

lemma E_up (k t : ℝ) (hk : 3 ≤ k) (hx : t ^ 2 < k) :
    t ^ 2 / 2 + Real.log (1 - t ^ 2 / k) * ((k - 3) / 2) ≤ 3 * (t ^ 2 / k) / 2 := by
  have hkpos : 0 < k := by linarith
  have hx1 : t ^ 2 / k < 1 := by rw [div_lt_one hkpos]; exact hx
  have hl : Real.log (1 - t ^ 2 / k) ≤ -(t ^ 2 / k) := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - t ^ 2 / k by linarith)]
  have hm0 : 0 ≤ (k - 3) / 2 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hl hm0
  have h2 : t ^ 2 / 2 + -(t ^ 2 / k) * ((k - 3) / 2) = 3 * (t ^ 2 / k) / 2 := by
    field_simp; ring
  linarith

lemma E_low (k t : ℝ) (hk : 3 ≤ k) (hxh : t ^ 2 / k ≤ 1 / 2) :
    -(t ^ 4 / (2 * k)) ≤ t ^ 2 / 2 + Real.log (1 - t ^ 2 / k) * ((k - 3) / 2) := by
  have hkpos : 0 < k := by linarith
  have hx0 : 0 ≤ t ^ 2 / k := by positivity
  have hl := log_lower (t ^ 2 / k) hx0 hxh
  have hm0 : 0 ≤ (k - 3) / 2 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hl hm0
  have hy : 0 ≤ t ^ 2 / k + (t ^ 2 / k) ^ 2 := by positivity
  have h2 : (k - 3) / 2 * (t ^ 2 / k + (t ^ 2 / k) ^ 2) ≤ k / 2 * (t ^ 2 / k + (t ^ 2 / k) ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hy
  have h3 : t ^ 2 / 2 - k / 2 * (t ^ 2 / k + (t ^ 2 / k) ^ 2) = -(t ^ 4 / (2 * k)) := by
    field_simp; ring
  nlinarith

lemma core_bound (k : ℝ) (hk : 3 ≤ k) (t K E φ : ℝ) (hφ : 0 < φ) (hK1 : 1 - 1 / k ≤ K)
    (hK2 : K ≤ 1) (hEu : E ≤ 3 * (t ^ 2 / k) / 2) (hx1 : t ^ 2 / k < 1)
    (hEl : t ^ 2 / k ≤ 1 / 2 → -(t ^ 4 / (2 * k)) ≤ E) :
    |K * φ * Real.exp E - φ| ≤ 12 * ((1 + t ^ 4) / k) * φ := by
  have hkpos : 0 < k := by linarith
  have hx0 : 0 ≤ t ^ 2 / k := by positivity
  have hK0 : 0 ≤ K := by
    have : (0 : ℝ) ≤ 1 - 1 / k := by rw [sub_nonneg, div_le_one hkpos]; linarith
    linarith
  have hxb : t ^ 2 / k ≤ (1 + t ^ 4) / k := div_le_div_of_nonneg_right (t2_le t) hkpos.le
  have hA0 : 0 ≤ (1 + t ^ 4) / k := by positivity
  rw [abs_le]; constructor
  · by_cases hxh : t ^ 2 / k ≤ 1 / 2
    · have hE' := hEl hxh
      have hexpE : Real.exp (-(t ^ 4 / (2 * k))) ≤ Real.exp E := Real.exp_le_exp.2 hE'
      have he1 := Real.add_one_le_exp (-(t ^ 4 / (2 * k)))
      have hy0 : 0 ≤ t ^ 4 / (2 * k) := by positivity
      have hlow : 1 - 1 / k - t ^ 4 / (2 * k) ≤ K * Real.exp E := by
        by_cases hy1 : t ^ 4 / (2 * k) ≤ 1
        · have h1 : (1 - 1 / k) * (1 - t ^ 4 / (2 * k)) ≤ K * (1 - t ^ 4 / (2 * k)) :=
            mul_le_mul_of_nonneg_right hK1 (by linarith)
          have h2 : K * (1 - t ^ 4 / (2 * k)) ≤ K * Real.exp E :=
            mul_le_mul_of_nonneg_left (by linarith) hK0
          have : 0 ≤ 1 / k * (t ^ 4 / (2 * k)) := by positivity
          nlinarith
        · have : 0 ≤ K * Real.exp E := mul_nonneg hK0 (Real.exp_pos _).le
          have : 0 ≤ 1 / k := by positivity
          linarith
      have hyb : 1 / k + t ^ 4 / (2 * k) ≤ (1 + t ^ 4) / k := by
        have h4 : 0 ≤ t ^ 4 := by positivity
        rw [div_add_div _ _ hkpos.ne' (by positivity), div_le_div_iff₀ (by positivity) hkpos]
        nlinarith [mul_nonneg (mul_nonneg hkpos.le hkpos.le) h4]
      have := mul_le_mul_of_nonneg_right hlow hφ.le
      nlinarith
    · push Not at hxh
      have hb : 1 ≤ 12 * ((1 + t ^ 4) / k) := by
        have hx2 : 1 / 4 ≤ (t ^ 2 / k) ^ 2 := by nlinarith
        have e : t ^ 4 = k ^ 2 * (t ^ 2 / k) ^ 2 := by field_simp
        have h1 : k / 4 ≤ (1 + t ^ 4) / k := by
          rw [le_div_iff₀ hkpos, e]
          nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg k)]
        linarith
      have : 0 ≤ K * φ * Real.exp E := by positivity
      nlinarith
  · have hexp : Real.exp E ≤ 1 + 12 * (t ^ 2 / k) := by
      have h1 : Real.exp E ≤ Real.exp (3 * (t ^ 2 / k) / 2) := Real.exp_le_exp.2 hEu
      have h2 := exp_le_one_add (3 * (t ^ 2 / k) / 2) (by positivity) (by linarith)
      linarith
    have h3 : K * φ * Real.exp E ≤ φ * (1 + 12 * (t ^ 2 / k)) := by
      calc K * φ * Real.exp E ≤ 1 * φ * Real.exp E := by gcongr
        _ ≤ φ * (1 + 12 * (t ^ 2 / k)) := by rw [one_mul]; gcongr
    nlinarith

lemma pdf_bound (k : ℕ) (hk : 3 ≤ k) (t : ℝ) :
    |sphPDF k t - gaussPDF t| ≤ 12 * ((1 + t ^ 4) / k) * gaussPDF t := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hφ := pdf_pos t
  have hsk0 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  unfold sphPDF
  split_ifs with hs
  · obtain ⟨hK1, hK2⟩ := K_bounds k hk
    have ht2 : t ^ 2 < k := by
      have := abs_lt.1 hs
      have hsk2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by linarith)
      nlinarith [sq_abs t, abs_nonneg t]
    have hx1 : t ^ 2 / k < 1 := by rw [div_lt_one hkpos]; exact ht2
    rw [psi_repr k t hx1]
    exact core_bound k hk' t _ _ _ hφ hK1 hK2 (E_up k t hk' ht2) hx1 (E_low k t hk')
  · push Not at hs
    have ht2 : (k : ℝ) ≤ t ^ 2 := by
      have := mul_self_le_mul_self hsk0 hs
      have hsk2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (by linarith)
      nlinarith [sq_abs t]
    have hb : 1 ≤ (1 + t ^ 4) / k := by
      rw [le_div_iff₀ hkpos]; nlinarith
    rw [zero_sub, abs_neg, abs_of_pos hφ]
    nlinarith

lemma lam_le (t : ℝ) (ht : t < 0) : gaussPDF t ≤ (1 - t) * gaussCDF t := by
  have h1 := uw_le_one t
  have h2 := lam_pos t
  have h3 := w_nonneg t
  have hl : millsLam t ≤ 1 - t := by
    by_contra hc; push Not at hc
    nlinarith
  have hc := cdf_pos t
  rw [lam_def, div_le_iff₀ hc] at hl
  exact hl

lemma meas_sphPDF (k : ℕ) : Measurable (sphPDF k) := by
  unfold sphPDF
  refine Measurable.ite (measurableSet_lt measurable_id.abs measurable_const) ?_ measurable_const
  fun_prop

lemma integrable_psi (k : ℕ) (hk : 3 ≤ k) : Integrable (sphPDF k) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set g : ℝ → ℝ := fun x => 12 / k * (gaussPDF x + x ^ 4 * gaussPDF x) with hg
  have hgi : Integrable g := ((integrable_pdf.add (integrable_pow_pdf 4)).const_mul (12 / k))
  refine Integrable.mono' (hgi.add integrable_pdf) (meas_sphPDF k).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h1 := pdf_bound k hk x
  have h2 : 12 * ((1 + x ^ 4) / k) * gaussPDF x = g x := by rw [hg]; simp only; ring
  rw [Real.norm_eq_abs]
  have := abs_sub_abs_le_abs_sub (sphPDF k x) (gaussPDF x)
  rw [abs_of_pos (pdf_pos x)] at this
  simp only [Pi.add_apply]; linarith

lemma psi_even (k : ℕ) (x : ℝ) : sphPDF k (-x) = sphPDF k x := by
  unfold sphPDF; rw [abs_neg, neg_sq]

lemma psi_zero_out (k : ℕ) (x : ℝ) (hx : Real.sqrt k < x) : sphPDF k x = 0 := by
  unfold sphPDF
  rw [if_neg]; rw [not_lt, abs_of_pos ((Real.sqrt_nonneg _).trans_lt hx)]; exact hx.le

lemma firstCoord_le (k : ℕ) (hk : 1 ≤ k) (y : RGGDetect.Sph k) : firstCoord y ≤ 1 := by
  unfold firstCoord
  rw [dif_pos (by omega)]
  have h1 : ‖(y : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
  have := (y : EuclideanSpace ℝ (Fin k)).norm_apply_le ⟨0, by omega⟩
  rw [h1, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

lemma unif_prob (m : ℕ) (hm : 1 ≤ m) : IsProbabilityMeasure (RGGDetect.unifSphere m) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    ⟨⟨EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ), 0, by
      intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v ⟨0, hm⟩) h
      simp at this⟩⟩
  unfold RGGDetect.unifSphere
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun h => (Measure.toSphere_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)

lemma meas_firstCoord (k : ℕ) : Measurable (firstCoord : RGGDetect.Sph k → ℝ) := by
  unfold firstCoord
  by_cases h : 0 < k
  · simp only [dif_pos h]
    exact ((continuous_apply _).comp (PiLp.continuous_ofLp 2 _ |>.comp continuous_subtype_val)).measurable
  · simp only [dif_neg h]; exact measurable_const

lemma total_one (k : ℕ) (hk : 3 ≤ k) : ∫ x, sphPDF k x = 1 := by
  have hint := integrable_psi k hk
  have h1 := integral_add_compl (s := Iic (Real.sqrt k)) measurableSet_Iic hint
  rw [compl_Iic, setIntegral_eq_zero_of_forall_eq_zero (t := Ioi (Real.sqrt (k : ℝ)))
    (fun x (hx : x ∈ Ioi (Real.sqrt (k : ℝ))) => psi_zero_out k x hx), add_zero,
    ← RGGThreshold.rbf_sphCDF_eq k hk] at h1
  rw [← h1]
  have := unif_prob k (by omega)
  unfold sphCDF
  have : {y : RGGDetect.Sph k | Real.sqrt k * firstCoord y ≤ Real.sqrt k} = univ := by
    ext y; simp only [mem_ofPred_eq, mem_univ, iff_true]
    have := firstCoord_le k (by omega) y
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  rw [this, probReal_univ]

lemma cdf_neg_psi (k : ℕ) (hk : 3 ≤ k) (c : ℝ) : sphCDF k (-c) = 1 - sphCDF k c := by
  have hint := integrable_psi k hk
  rw [RGGThreshold.rbf_sphCDF_eq k hk, RGGThreshold.rbf_sphCDF_eq k hk, ← integral_comp_neg_Ioi]
  simp_rw [psi_even]
  have h1 := integral_add_compl (s := Iic c) measurableSet_Iic hint
  rw [compl_Iic, total_one k hk] at h1
  linarith

lemma cont_psiCDF (k : ℕ) (hk : 3 ≤ k) : Continuous (sphCDF k) := by
  have hint := integrable_psi k hk
  have : sphCDF k = fun t => sphCDF k 0 + ∫ x in (0 : ℝ)..t, sphPDF k x := by
    funext t
    rw [← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn,
      RGGThreshold.rbf_sphCDF_eq k hk, RGGThreshold.rbf_sphCDF_eq k hk]
    ring
  rw [this]
  exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => hint.intervalIntegrable) 0)

end RBFup

open RBFup in
theorem solution (k : ℕ) (hk : 3 ≤ k) (c : ℝ) :
    (RGGDetect.unifSphere k).real {y | c ≤ Real.sqrt k * RGGThreshold.firstCoord y} =
      RGGThreshold.sphCDF k (-c) := by
  have := unif_prob k (by omega)
  have hf : Measurable (fun y : RGGDetect.Sph k => Real.sqrt k * RGGThreshold.firstCoord y) :=
    (meas_firstCoord k).const_mul _
  have hc : {y : RGGDetect.Sph k | c ≤ Real.sqrt k * RGGThreshold.firstCoord y} =
      {y | Real.sqrt k * RGGThreshold.firstCoord y < c}ᶜ := by
    ext y; simp [not_lt]
  have hms : MeasurableSet {y : RGGDetect.Sph k | Real.sqrt k * RGGThreshold.firstCoord y < c} :=
    measurableSet_lt hf measurable_const
  rw [hc, probReal_compl_eq_one_sub hms, cdf_neg_psi k hk c]
  congr 1
  apply le_antisymm
  · unfold RGGThreshold.sphCDF
    exact measureReal_mono (fun y (hy : _ < c) => le_of_lt hy)
  · have hcont := cont_psiCDF k hk
    have ht : Filter.Tendsto (fun n : ℕ => c - 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 c) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := (tendsto_const_nhds (x := c)).sub h1
      simpa using h2
    refine le_of_tendsto' ((hcont.tendsto c).comp ht) (fun n => ?_)
    simp only [Function.comp]
    unfold RGGThreshold.sphCDF
    refine measureReal_mono ?_
    intro y hy
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [Set.mem_ofPred_eq] at hy ⊢
    linarith
