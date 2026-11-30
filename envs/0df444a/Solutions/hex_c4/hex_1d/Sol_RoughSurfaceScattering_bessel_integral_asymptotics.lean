-- Prove2me | solution 1 for RoughSurfaceScattering.bessel_integral_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T07:29:58.415545+00:00
-- url     : https://prove2.me/submissions/2a95b75a-e36f-4ec8-a1fd-8e758763379c

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_1c.hex_99.Thm_RoughSurfaceScattering_stationary_phase_interior

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering



lemma cos_crit (t : ℝ) (ht : t ∈ Set.Icc 0 Real.pi) : deriv Real.sin t = 0 ↔ t = Real.pi / 2 := by
  rw [Real.deriv_sin]
  constructor
  · intro h
    have hπ2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    exact Real.injOn_cos ht hπ2 (by rw [h, Real.cos_pi_div_two])
  · intro h; rw [h, Real.cos_pi_div_two]

lemma dd_sin : deriv (deriv Real.sin) (Real.pi / 2) = -1 := by
  rw [Real.deriv_sin, Real.deriv_cos']
  simp [Real.sin_pi_div_two]

lemma integrand_re (x θ : ℝ) (g : ℝ) :
    (Complex.exp (Complex.I * ((x : ℂ) * (Real.sin θ : ℂ))) * (g : ℂ)).re =
      Real.cos (x * Real.sin θ) * g := by
  rw [show Complex.I * ((x : ℂ) * (Real.sin θ : ℂ)) = ((x * Real.sin θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]

lemma integrand_I_re (x θ : ℝ) :
    (Complex.I * (Complex.exp (Complex.I * ((x : ℂ) * (Real.sin θ : ℂ))) * (Real.sin θ : ℂ))).re =
      -(Real.sin (x * Real.sin θ) * Real.sin θ) := by
  rw [show Complex.I * ((x : ℂ) * (Real.sin θ : ℂ)) = ((x * Real.sin θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma re_integral (f : ℝ → ℂ) (hf : Continuous f) (a b : ℝ) :
    (∫ t in a..b, f t).re = ∫ t in a..b, (f t).re := by
  have := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (a := a) (b := b)
    (hf.intervalIntegrable a b)
  simp only [Complex.reCLM_apply] at this
  exact this.symm

lemma sqrt_pi_eq : Real.sqrt (2 * Real.pi / |(-1 : ℝ)|) * 1 / Real.pi = Real.sqrt (2 / Real.pi) := by
  rw [abs_neg, abs_one, div_one, mul_one]
  have hp := Real.pi_pos
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
  field_simp

theorem solution :
    Filter.Tendsto (fun x : ℝ => Real.sqrt x *
        (1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) -
        Real.sqrt (2 / Real.pi) * Real.cos (x - Real.pi / 4)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun x : ℝ => Real.sqrt x *
        deriv (fun y : ℝ => 1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (y * Real.sin θ)) x +
        Real.sqrt (2 / Real.pi) * Real.sin (x - Real.pi / 4)) Filter.atTop (nhds 0) := by
  have hp := Real.pi_pos
  have hcrit := cos_crit
  have hπ : (0 : ℝ) < Real.pi / 2 := by positivity
  have hπ' : Real.pi / 2 < Real.pi := by linarith
  have h2 : deriv (deriv Real.sin) (Real.pi / 2) < 0 := by rw [dd_sin]; norm_num
  have S1 := stationary_phase_interior Real.sin (fun _ => 1) Real.contDiff_sin contDiff_const
    0 Real.pi (Real.pi / 2) hπ hπ' hcrit h2
  have S2 := stationary_phase_interior Real.sin Real.sin Real.contDiff_sin Real.contDiff_sin
    0 Real.pi (Real.pi / 2) hπ hπ' hcrit h2
  simp only [dd_sin, Real.sin_pi_div_two] at S1 S2
  have hre := Complex.continuous_re.tendsto (0 : ℂ)
  simp only [Complex.zero_re] at hre
  constructor
  · have T := (hre.comp S1).const_mul (1 / Real.pi)
    rw [mul_zero] at T
    refine T.congr fun x => ?_
    simp only [Function.comp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [re_integral _ (by fun_prop)]
    simp only [integrand_re, mul_one]
    rw [show Complex.I * ((x : ℂ) * ((1 : ℝ) : ℂ) - (Real.pi : ℂ) / 4) =
      ((x - Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
    have e := sqrt_pi_eq
    rw [← e]
    ring
  · -- derivative under the integral
    have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ∫ θ in (0 : ℝ)..Real.pi, Real.cos (y * Real.sin θ))
        (∫ θ in (0 : ℝ)..Real.pi, -(Real.sin (x * Real.sin θ) * Real.sin θ)) x := by
      intro x
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F' := fun y θ => -(Real.sin (y * Real.sin θ) * Real.sin θ)) (bound := fun _ => 1)
        (s := Set.univ) Filter.univ_mem (Filter.Eventually.of_forall fun y =>
          (Continuous.aestronglyMeasurable (by fun_prop)))
        ((Continuous.intervalIntegrable (by fun_prop) _ _))
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_ intervalIntegrable_const ?_).2
      · refine ae_of_all _ fun θ _ y _ => ?_
        rw [norm_neg, norm_mul]
        exact mul_le_one₀ (by simpa using Real.abs_sin_le_one _) (norm_nonneg _)
          (by simpa using Real.abs_sin_le_one _)
      · refine ae_of_all _ fun θ _ y _ => ?_
        have := ((hasDerivAt_id y).mul_const (Real.sin θ)).cos
        simpa [mul_comm] using this
    have S2' := S2.const_mul Complex.I
    rw [mul_zero] at S2'
    have T := (hre.comp S2').const_mul (1 / Real.pi)
    rw [mul_zero] at T
    refine T.congr fun x => ?_
    rw [((hd x).const_mul (1 / Real.pi)).deriv]
    simp only [Function.comp, mul_sub, Complex.sub_re]
    rw [show Complex.I * ((Real.sqrt x : ℂ) * ∫ t in (0 : ℝ)..Real.pi,
        Complex.exp (Complex.I * ((x : ℂ) * (Real.sin t : ℂ))) * (Real.sin t : ℂ)) =
        (Real.sqrt x : ℂ) * ∫ t in (0 : ℝ)..Real.pi,
          Complex.I * (Complex.exp (Complex.I * ((x : ℂ) * (Real.sin t : ℂ))) * (Real.sin t : ℂ)) by
      rw [intervalIntegral.integral_const_mul]; ring]
    rw [Complex.re_ofReal_mul, re_integral _ (by fun_prop)]
    simp only [integrand_I_re]
    rw [show Complex.I * (((Real.sqrt (2 * Real.pi / |(-1 : ℝ)|) * 1 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((x : ℂ) * ((1 : ℝ) : ℂ)) - Complex.I * ((Real.pi : ℂ) / 4))) =
        ((Real.sqrt (2 * Real.pi / |(-1 : ℝ)|) * 1 : ℝ) : ℂ) *
          (Complex.I * Complex.exp (((x - Real.pi / 4 : ℝ) : ℂ) * Complex.I)) by
      push_cast; ring_nf]
    rw [Complex.re_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    have e := sqrt_pi_eq
    rw [← e]
    ring
