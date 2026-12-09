-- Prove2me | solution 1 for Helfgott.Gr_rotation_bound_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T12:01:38.802744+00:00
-- url     : https://prove2.me/submissions/b1f91d7b-ef68-4758-bb74-d34619fcebe9

import Mathlib
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Gamma
import Definitions.hex_8f.hex_6e.Def_Helfgott_MellinRotate
open Complex MeasureTheory Set Filter Topology
open scoped Real
open Helfgott

theorem re_exponent (δ θ r : ℝ) :
    (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I)).re =
      -r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ := by
  have h1 : cexp (2 * θ * I) = ((Real.cos (2 * θ) : ℝ) : ℂ) + ((Real.sin (2 * θ) : ℝ) : ℂ) * I := by
    rw [show (2 : ℂ) * θ * I = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : cexp (θ * I) = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e : -(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I) =
      ((-r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ : ℝ) : ℂ) +
        ((-r ^ 2 * Real.sin (2 * θ) / 2 + 2 * π * δ * r * Real.cos θ : ℝ) : ℂ) * I := by
    rw [h1, h2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem norm_Jr (s : ℂ) (δ θ : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖Jr s δ θ r‖ = r ^ (s.re + 1) *
      Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ) := by
  rw [Jr, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.norm_exp,
    Complex.norm_exp, re_exponent]
  have : (↑θ * I * (s + 2)).re = -θ * s.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Complex.add_re, Complex.one_re, mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem norm_Pr (s : ℂ) (δ θ : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖Pr s δ θ r‖ = r ^ (s.re + 2) *
      Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ) := by
  rw [Pr, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.norm_exp,
    Complex.norm_exp, re_exponent]
  have : (↑θ * I * (s + 2)).re = -θ * s.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Complex.add_re, Complex.re_ofNat, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- `∂_θ Jr = Dr`. -/
theorem hasDerivAt_Jr_theta (s : ℂ) (δ r θ : ℝ) :
    HasDerivAt (fun θ : ℝ => Jr s δ θ r) (Dr s δ θ r) θ := by
  have hθ : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θ := (hasDerivAt_id θ).ofReal_comp
  have h1 : HasDerivAt (fun θ : ℝ => cexp (θ * I * (s + 2)))
      (cexp (θ * I * (s + 2)) * (I * (s + 2))) θ := by
    have := ((hθ.mul_const I).mul_const (s + 2)).cexp
    convert this using 1; ring
  have h2 : HasDerivAt (fun θ : ℝ => cexp (2 * θ * I)) (cexp (2 * θ * I) * (2 * I)) θ := by
    have := ((hθ.const_mul 2).mul_const I).cexp
    convert this using 1; ring
  have h3 : HasDerivAt (fun θ : ℝ => cexp (θ * I)) (cexp (θ * I) * I) θ := by
    have := (hθ.mul_const I).cexp
    convert this using 1; ring
  have hE : HasDerivAt (fun θ : ℝ => -(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 +
      2 * π * I * δ * r * cexp (θ * I))
      (-(r : ℂ) ^ 2 * (cexp (2 * θ * I) * (2 * I)) / 2 + 2 * π * I * δ * r * (cexp (θ * I) * I)) θ :=
    ((h2.const_mul (-(r : ℂ) ^ 2)).div_const 2).add (h3.const_mul (2 * π * I * δ * r))
  refine ((h1.const_mul ((r : ℂ) ^ (s + 1))).mul hE.cexp).congr_deriv ?_
  simp only [Dr, Jr]; ring

/-- `∂_r Pr = Dr / i` for `r > 0`. -/
theorem hasDerivAt_Pr_r (s : ℂ) (δ θ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => Pr s δ θ r) (-I * Dr s δ θ r) r := by
  have hr' : (r : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hr
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (s + 2)) ((s + 2) * (r : ℂ) ^ (s + 2 - 1)) r :=
    ((hasDerivAt_id (r : ℂ)).cpow_const hr').comp_ofReal.congr_deriv (by simp)
  have hy : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
  have hE : HasDerivAt (fun y : ℝ => -(y : ℂ) ^ 2 * cexp (2 * θ * I) / 2 +
      2 * π * I * δ * y * cexp (θ * I))
      (-(2 * (r : ℂ)) * cexp (2 * θ * I) / 2 + 2 * π * I * δ * cexp (θ * I)) r := by
    have h1 := ((hy.pow 2).neg.mul_const (cexp (2 * θ * I))).div_const 2
    have h2 := (hy.const_mul (2 * π * I * δ)).mul_const (cexp (θ * I))
    exact (h1.add h2).congr_deriv (by simp)
  refine ((hc.mul_const (cexp (θ * I * (s + 2)))).mul hE.cexp).congr_deriv ?_
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : (r : ℂ) ^ (s + 2 - 1) = (r : ℂ) ^ (s + 1) := by ring_nf
  have e2 : (r : ℂ) ^ (s + 2) = (r : ℂ) ^ (s + 1) * r := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.cpow_add _ _ hr0, Complex.cpow_one]
  rw [e1, e2]
  have hII : -I * I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  simp only [Dr]
  rw [show -I * (Jr s δ θ r * (I * ((s + 2) - (r : ℂ) ^ 2 * cexp (2 * θ * I) +
      2 * π * I * δ * r * cexp (θ * I)))) = Jr s δ θ r * ((s + 2) - (r : ℂ) ^ 2 * cexp (2 * θ * I) +
      2 * π * I * δ * r * cexp (θ * I)) * (-I * I) by ring, hII, mul_one]
  simp only [Jr]
  ring

/-! ## Integrability and the vanishing of `∫ ∂_θ` -/

theorem exp_quad_le {a b r : ℝ} (ha : 0 < a) :
    Real.exp (-a * r ^ 2 + b * r) ≤ Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : 0 ≤ (a / 2) * (r - b / a) ^ 2 := by positivity
  have e : (a / 2) * (r - b / a) ^ 2 = a / 2 * r ^ 2 - b * r + b ^ 2 / (2 * a) := by
    field_simp; ring
  nlinarith

theorem integrableOn_rpow_mul_exp_quad {p a b : ℝ} (hp : -1 < p) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ p * Real.exp (-a * r ^ 2 + b * r)) (Ioi 0) := by
  have hi := (integrableOn_rpow_mul_exp_neg_mul_sq (half_pos ha) hp).const_mul
    (Real.exp (b ^ 2 / (2 * a)))
  refine hi.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioi
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hr))).mul
      (by fun_prop)).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := Real.rpow_nonneg (le_of_lt hr) p; positivity)]
    have h := exp_quad_le (b := b) (r := r) ha
    have hp0 : 0 ≤ r ^ p := Real.rpow_nonneg (le_of_lt hr) p
    calc r ^ p * Real.exp (-a * r ^ 2 + b * r)
        ≤ r ^ p * (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2)) :=
          mul_le_mul_of_nonneg_left h hp0
      _ = Real.exp (b ^ 2 / (2 * a)) * (r ^ p * Real.exp (-(a / 2) * r ^ 2)) := by ring

theorem tendsto_rpow_mul_exp_quad {p a b : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => r ^ p * Real.exp (-a * r ^ 2 + b * r)) atTop (𝓝 0) := by
  have h1 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (half_pos ha) p).trans_tendsto
    (by
      have : Tendsto (fun x : ℝ => -(1 / 2) * x) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by norm_num)
      exact Real.tendsto_exp_atBot.comp this)
  have h2 := h1.const_mul (Real.exp (b ^ 2 / (2 * a)))
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have := Real.rpow_nonneg (le_of_lt hr) p; positivity
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h := exp_quad_le (b := b) (r := r) ha
    have hp0 : 0 ≤ r ^ p := Real.rpow_nonneg (le_of_lt hr) p
    calc r ^ p * Real.exp (-a * r ^ 2 + b * r)
        ≤ r ^ p * (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2)) :=
          mul_le_mul_of_nonneg_left h hp0
      _ = Real.exp (b ^ 2 / (2 * a)) * (r ^ p * Real.exp (-(a / 2) * r ^ 2)) := by ring

/-- Uniform bound on the rotated integrand for `|θ| ≤ θ₁`. -/
theorem norm_Jr_le (s : ℂ) (δ : ℝ) {θ θ₁ r : ℝ} (hr : 0 < r) (hθ : |θ| ≤ θ₁) (hθ₁ : θ₁ ≤ π / 2) :
    ‖Jr s δ θ r‖ ≤ Real.exp (θ₁ * |s.im|) *
      (r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ₁) / 2) * r ^ 2 + (2 * π * |δ|) * r)) := by
  rw [norm_Jr s δ θ hr]
  have hc : Real.cos (2 * θ₁) ≤ Real.cos (2 * θ) := by
    rw [← Real.cos_abs (2 * θ), abs_mul, abs_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith)
  have h1 : -θ * s.im ≤ θ₁ * |s.im| := by
    have := neg_abs_le (θ * s.im); rw [abs_mul] at this
    nlinarith [abs_nonneg s.im, abs_nonneg θ, neg_le_abs (θ * s.im)]
  have h2 : -(2 * π * δ * r * Real.sin θ) ≤ 2 * π * |δ| * r := by
    have hs := Real.abs_sin_le_one θ
    have : |2 * π * δ * r * Real.sin θ| ≤ 2 * π * |δ| * r := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), abs_of_pos hr]
      exact mul_le_of_le_one_right (by positivity) hs
    linarith [neg_abs_le (2 * π * δ * r * Real.sin θ)]
  have h3 : -(r ^ 2 * Real.cos (2 * θ) / 2) ≤ -(Real.cos (2 * θ₁) / 2) * r ^ 2 := by
    nlinarith [sq_nonneg r]
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.rpow_nonneg hr.le _)

theorem continuousOn_Jr (s : ℂ) (δ θ : ℝ) : ContinuousOn (Jr s δ θ) (Ioi 0) := by
  intro r hr
  refine ContinuousAt.continuousWithinAt ?_
  unfold Jr
  have h1 : ContinuousAt (fun r : ℝ => (r : ℂ) ^ (s + 1)) r :=
    Complex.continuousAt_ofReal_cpow_const r (s + 1) (Or.inr (ne_of_gt hr))
  exact (h1.mul continuousAt_const).mul (by fun_prop)

theorem continuousOn_Dr (s : ℂ) (δ θ : ℝ) : ContinuousOn (Dr s δ θ) (Ioi 0) := by
  refine (continuousOn_Jr s δ θ).mul ?_
  exact Continuous.continuousOn (by fun_prop)

theorem integrableOn_Jr (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re) :
    IntegrableOn (Jr s δ θ) (Ioi 0) := by
  have hc : 0 < Real.cos (2 * |θ|) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * |θ|) ⟨by linarith [abs_nonneg θ, Real.pi_pos],
      by linarith⟩
    positivity
  refine ((integrableOn_rpow_mul_exp_quad (p := s.re + 1) (b := 2 * π * |δ|) (by linarith)
    hc).const_mul (Real.exp (|θ| * |s.im|))).mono' ((continuousOn_Jr s δ θ).aestronglyMeasurable
    measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
  exact norm_Jr_le s δ hr le_rfl (by linarith [Real.pi_pos])

theorem norm_Dr_le (s : ℂ) (δ θ r : ℝ) (hr : 0 < r) :
    ‖Dr s δ θ r‖ ≤ ‖Jr s δ θ r‖ * (‖s + 2‖ + r ^ 2 + 2 * π * |δ| * r) := by
  rw [Dr, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_mul, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))) (le_of_eq ?_)
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      show (2 : ℂ) * θ * I = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_I, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos Real.pi_pos]
    norm_num

theorem integrableOn_Dr_bound (s : ℂ) (δ : ℝ) {θ₁ : ℝ} (hθ₁ : θ₁ < π / 4) (hθ₀ : 0 ≤ θ₁)
    (hs : -2 < s.re) :
    IntegrableOn (fun r => Real.exp (θ₁ * |s.im|) *
      (r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ₁) / 2) * r ^ 2 + (2 * π * |δ|) * r)) *
        (‖s + 2‖ + r ^ 2 + 2 * π * |δ| * r)) (Ioi 0) := by
  have hc : 0 < Real.cos (2 * θ₁) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * θ₁) ⟨by linarith [Real.pi_pos], by linarith⟩
    positivity
  have i0 := integrableOn_rpow_mul_exp_quad (p := s.re + 1) (b := 2 * π * |δ|) (by linarith) hc
  have i2 := integrableOn_rpow_mul_exp_quad (p := s.re + 3) (b := 2 * π * |δ|) (by linarith) hc
  have i1 := integrableOn_rpow_mul_exp_quad (p := s.re + 2) (b := 2 * π * |δ|) (by linarith) hc
  have i := ((i0.const_mul ‖s + 2‖).add (i2.add (i1.const_mul (2 * π * |δ|)))).const_mul
    (Real.exp (θ₁ * |s.im|))
  refine IntegrableOn.congr_fun (μ := volume) (s := Ioi (0:ℝ)) i (fun r hr => ?_) measurableSet_Ioi
  have hr : (0:ℝ) < r := hr
  have e2 : r ^ (s.re + 3) = r ^ (s.re + 1) * r ^ 2 := by
    rw [show s.re + 3 = (s.re + 1) + 2 by ring, Real.rpow_add hr, Real.rpow_two]
  have e1 : r ^ (s.re + 2) = r ^ (s.re + 1) * r := by
    rw [show s.re + 2 = (s.re + 1) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
  simp only [Pi.add_apply]
  rw [e2, e1]; ring

/-- `∫₀^∞ ∂_θ Jr dr = 0`. -/
theorem integral_Dr_eq_zero (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re) :
    ∫ r in Ioi (0:ℝ), Dr s δ θ r = 0 := by
  have hc : 0 < Real.cos (2 * |θ|) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * |θ|) ⟨by linarith [abs_nonneg θ, Real.pi_pos],
      by linarith⟩
    positivity
  have hint : IntegrableOn (Dr s δ θ) (Ioi 0) := by
    refine (integrableOn_Dr_bound s δ (θ₁ := |θ|) hθ (abs_nonneg θ) hs).mono'
      ((continuousOn_Dr s δ θ).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    have hr' : (0:ℝ) < r := hr
    refine (norm_Dr_le s δ θ r hr').trans ?_
    exact mul_le_mul_of_nonneg_right (norm_Jr_le s δ hr' le_rfl (by linarith [Real.pi_pos]))
      (by positivity)
  have hs2 : (0:ℝ) < (s + 2).re := by simp; linarith
  have hcont : ContinuousWithinAt (Pr s δ θ) (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    unfold Pr
    exact ((Complex.continuousAt_ofReal_cpow_const 0 (s + 2) (Or.inl hs2)).mul
      continuousAt_const).mul (by fun_prop)
  have hlim : Tendsto (Pr s δ θ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_rpow_mul_exp_quad (p := s.re + 2) (b := 2 * π * |δ|) hc).const_mul
      (Real.exp (|θ| * |s.im|))
    rw [mul_zero] at h
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [norm_Pr s δ θ hr]
    have hJ := norm_Jr_le s δ hr (le_refl |θ|) (by linarith [Real.pi_pos])
    rw [norm_Jr s δ θ hr] at hJ
    have e1 : r ^ (s.re + 2) = r ^ (s.re + 1) * r := by
      rw [show s.re + 2 = (s.re + 1) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
    rw [e1]
    calc r ^ (s.re + 1) * r * Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 -
          2 * π * δ * r * Real.sin θ)
        = r * (r ^ (s.re + 1) * Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 -
          2 * π * δ * r * Real.sin θ)) := by ring
      _ ≤ r * (Real.exp (|θ| * |s.im|) * (r ^ (s.re + 1) *
          Real.exp (-(Real.cos (2 * |θ|) / 2) * r ^ 2 + 2 * π * |δ| * r))) :=
          mul_le_mul_of_nonneg_left hJ hr.le
      _ = Real.exp (|θ| * |s.im|) * (r ^ (s.re + 1) * r *
          Real.exp (-(Real.cos (2 * |θ|) / 2) * r ^ 2 + 2 * π * |δ| * r)) := by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun r hr => hasDerivAt_Pr_r s δ θ hr)
    (hint.const_mul (-I)) hlim
  have hP0 : Pr s δ θ 0 = 0 := by
    unfold Pr
    rw [Complex.ofReal_zero, Complex.zero_cpow (by intro h; rw [h] at hs2; simp at hs2)]
    simp
  rw [hP0, sub_zero, integral_const_mul] at h
  have hI : (-I : ℂ) ≠ 0 := by simp
  exact (mul_eq_zero.1 h).resolve_left hI

/-! ## The rotated integral does not depend on `θ` -/


theorem hasDerivAt_Gr (s : ℂ) (δ : ℝ) {θ₀ : ℝ} (hθ : |θ₀| < π / 4) (hs : -2 < s.re) :
    HasDerivAt (fun θ => Gr s δ θ) 0 θ₀ := by
  set ε := (π / 4 - |θ₀|) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set θ₁ := |θ₀| + ε with hθ₁def
  have hθ₁ : θ₁ < π / 4 := by rw [hθ₁def, hε]; linarith
  have hθ₁0 : 0 ≤ θ₁ := by rw [hθ₁def]; positivity
  have hball : ∀ θ ∈ Metric.ball θ₀ ε, |θ| ≤ θ₁ := fun θ hθ => by
    rw [Metric.mem_ball, Real.dist_eq] at hθ
    have := abs_sub_abs_le_abs_sub θ θ₀
    rw [hθ₁def]; linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun θ r => Jr s δ θ r) (F' := fun θ r => Dr s δ θ r) (x₀ := θ₀)
    (bound := fun r => Real.exp (θ₁ * |s.im|) * (r ^ (s.re + 1) *
      Real.exp (-(Real.cos (2 * θ₁) / 2) * r ^ 2 + (2 * π * |δ|) * r)) *
        (‖s + 2‖ + r ^ 2 + 2 * π * |δ| * r))
    (Metric.ball_mem_nhds θ₀ hε0)
    (Filter.Eventually.of_forall fun θ =>
      (continuousOn_Jr s δ θ).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_Jr s δ hθ hs)
    ((continuousOn_Dr s δ θ₀).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr θ hθ => by
      have hr' : (0:ℝ) < r := hr
      refine (norm_Dr_le s δ θ r hr').trans ?_
      exact mul_le_mul_of_nonneg_right
        (norm_Jr_le s δ hr' (hball θ hθ) (by linarith [Real.pi_pos])) (by positivity)))
    (integrableOn_Dr_bound s δ hθ₁ hθ₁0 hs)
    (Filter.Eventually.of_forall fun r θ _ => hasDerivAt_Jr_theta s δ r θ)
  have h2 := h.2
  rw [integral_Dr_eq_zero s δ hθ hs] at h2
  exact h2

theorem Gr_eq (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re) :
    Gr s δ θ = Gr s δ 0 := by
  have hmem : ∀ {t : ℝ}, |t| < π / 4 → t ∈ Ioo (-(π / 4)) (π / 4) := fun {t} h =>
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h := (convex_Ioo (-(π / 4)) (π / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun θ => Gr s δ θ) (f' := fun _ => (0 : ℂ)) (C := 0)
    (fun t (ht : t ∈ Ioo (-(π / 4)) (π / 4)) => (hasDerivAt_Gr s δ (abs_lt.2 ⟨ht.1, ht.2⟩) hs).hasDerivWithinAt)
    (fun _ _ => by simp) (hmem (by rw [abs_zero]; positivity)) (hmem hθ)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

/-! ## The bound -/

theorem norm_Gr_le (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re)
    (hsg : 0 ≤ θ * s.im) :
    ‖Gr s δ 0‖ ≤ Real.exp (-(|θ| * |s.im|)) * ∫ r in Ioi (0:ℝ),
      r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ) / 2) * r ^ 2 + (2 * π * |δ| * |Real.sin θ|) * r) := by
  rw [← Gr_eq s δ hθ hs, Gr]
  have hc : 0 < Real.cos (2 * θ) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * θ) ⟨by linarith [neg_abs_le θ, Real.pi_pos],
      by linarith [le_abs_self θ]⟩
    positivity
  have hi := integrableOn_rpow_mul_exp_quad (p := s.re + 1) (b := 2 * π * |δ| * |Real.sin θ|)
    (by linarith) hc
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_))
  have hr' : (0:ℝ) < r := hr
  rw [norm_Jr s δ θ hr', mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hr'.le _)
  have h1 : -θ * s.im = -(|θ| * |s.im|) := by
    rw [← abs_mul, abs_of_nonneg hsg]; ring
  have h2 : -(2 * π * δ * r * Real.sin θ) ≤ 2 * π * |δ| * |Real.sin θ| * r := by
    have : |2 * π * δ * r * Real.sin θ| = 2 * π * |δ| * |Real.sin θ| * r := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), abs_of_pos hr']
      ring
    linarith [neg_abs_le (2 * π * δ * r * Real.sin θ)]
  rw [h1]; nlinarith

theorem solution (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re)
    (hsg : 0 ≤ θ * s.im) :
    ‖Gr s δ 0‖ ≤ Real.exp (-(|θ| * |s.im|)) * ∫ r in Ioi (0:ℝ),
      r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ) / 2) * r ^ 2 + (2 * π * |δ| * |Real.sin θ|) * r) :=
  norm_Gr_le s δ hθ hs hsg
