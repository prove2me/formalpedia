-- Prove2me | solution 1 for MFHeisGibbs.kernel_measure_fourier_mass
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T01:16:27.064793+00:00
-- url     : https://prove2.me/submissions/19cfcada-53ba-4f31-b003-4c1264f9ba2c

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Complex MeasureTheory Set

namespace PhaseDiagram

private noncomputable def halfParameter (q : ℝ) : ℂ := 1 / 2 + (q : ℂ) * I

/-- Euler's reflection formula evaluated on the vertical line of real part one half. -/
private theorem beta_half (q : ℝ) :
    betaIntegral (halfParameter q) (1 - halfParameter q) =
      ((Real.pi / Real.cosh (Real.pi * q) : ℝ) : ℂ) := by
  rw [betaIntegral_eq_Gamma_mul_div]
  · rw [show halfParameter q + (1 - halfParameter q) = 1 by ring,
      Gamma_one, div_one, Gamma_mul_Gamma_one_sub]
    have phase : (Real.pi : ℂ) * halfParameter q =
        ((Real.pi * q : ℝ) : ℂ) * I + Real.pi / 2 := by
      simp only [halfParameter, ofReal_mul]
      ring
    rw [phase, Complex.sin_add_pi_div_two, Complex.cos_mul_I, ← Complex.ofReal_cosh,
      Complex.ofReal_div]
  · norm_num [halfParameter, Complex.mul_re]
  · norm_num [halfParameter, Complex.mul_re]

private theorem sigmoid_weight (x : ℝ) :
    Real.sigmoid x * Real.exp (-x / 2) = (2 * Real.cosh (x / 2))⁻¹ := by
  let y := Real.exp (x/2)
  have hy : y ≠ 0 := (Real.exp_pos _).ne'
  have h : Real.exp (-x) = y⁻¹ * y⁻¹ := by
    calc
      _ = Real.exp (-(x/2) + -(x/2)) := by congr 1; ring
      _ = _ := by rw [Real.exp_add, Real.exp_neg]
  rw [Real.sigmoid_def, h, Real.cosh_eq, show -x / 2 = -(x/2) by ring, Real.exp_neg]
  change (1 + y⁻¹ * y⁻¹)⁻¹ * y⁻¹ = (2 * ((y + y⁻¹) / 2))⁻¹
  have hpos : 0 < y := Real.exp_pos _
  field_simp

private theorem sigmoid_beta_density (q x : ℝ) :
    let u := Real.sigmoid x
    ((u * (1-u) : ℝ) : ℂ) * ((u : ℂ) ^ (halfParameter q - 1) *
      ((1-u : ℝ) : ℂ) ^ ((1-halfParameter q) - 1)) =
      Complex.exp (I * (q : ℂ) * (x : ℂ)) * ((2 * Real.cosh (x/2))⁻¹ : ℝ) := by
  intro u
  let v := 1-u
  have hu : 0 < u := Real.sigmoid_pos _
  have hv : 0 < v := sub_pos.mpr (Real.sigmoid_lt_one _)
  have hvexp : v = u * Real.exp (-x) := by
    change 1 - Real.sigmoid x = Real.sigmoid x * Real.exp (-x)
    rw [Real.sigmoid_mul_rexp_neg, Real.sigmoid_neg]
  have logv : Real.log v = Real.log u - x := by rw [hvexp, Real.log_mul hu.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  change ((u*v : ℝ) : ℂ) * ((u : ℂ) ^ _ * (v : ℂ) ^ _) = _
  rw [Complex.ofReal_mul]
  have shift (t : ℝ) (ht : 0 < t) (z : ℂ) :
      (t : ℂ) * (t : ℂ) ^ (z-1) = (t : ℂ) ^ z := by
    have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    conv_lhs => lhs; rw [← Complex.cpow_one (t : ℂ)]
    rw [← Complex.cpow_add _ _ hn, show 1+(z-1) = z by ring]
  rw [show (u : ℂ) * v * (_ * _) =
      ((u : ℂ) * (u : ℂ) ^ (halfParameter q - 1)) *
      ((v : ℂ) * (v : ℂ) ^ ((1 - halfParameter q) - 1)) by ring,
    shift u hu, shift v hv,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne'),
    ← Complex.ofReal_log hu.le, ← Complex.ofReal_log hv.le, logv, Complex.ofReal_sub,
    ← Complex.exp_add]
  rw [show (Real.log u : ℂ) * halfParameter q +
      ((Real.log u : ℂ) - (x : ℂ)) * (1-halfParameter q) =
      I*(q : ℂ)*(x : ℂ) + ((Real.log u : ℂ) + ((-x/2 : ℝ) : ℂ)) by
      dsimp [halfParameter]; push_cast; ring, Complex.exp_add, ← Complex.ofReal_add,
    ← Complex.ofReal_exp, Real.exp_add, Real.exp_log hu, sigmoid_weight]

/-- A portable unit-scale version for the mission's older Mathlib pin. -/
theorem modular_kernel_transform (q : ℝ) :
    ∫ x : ℝ, Complex.exp (I * (q : ℂ) * (x : ℂ)) * ((2 * Real.cosh (x / 2))⁻¹ : ℝ) =
      ((Real.pi / Real.cosh (Real.pi*q) : ℝ) : ℂ) := by
  let G (u : ℝ) : ℂ := (u : ℂ) ^ (halfParameter q - 1) *
    ((1-u : ℝ) : ℂ) ^ ((1 - halfParameter q) - 1)
  let D x := Real.sigmoid x * (1 - Real.sigmoid x)
  have jac := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x (_ : x ∈ (univ : Set ℝ)) => (Real.hasDerivAt_sigmoid x).hasFDerivAt.hasFDerivWithinAt)
    Real.sigmoid_injective.injOn G
  rw [Set.image_univ, Real.range_sigmoid, Measure.restrict_univ] at jac
  have det (x : ℝ) :
      (ContinuousLinearMap.toSpanSingleton ℝ (D x) : ℝ →ₗ[ℝ] ℝ).det = D x := by
    simp
  have applyJac (x : ℝ) :
      |(ContinuousLinearMap.toSpanSingleton ℝ (D x) : ℝ →ₗ[ℝ] ℝ).det| • G (Real.sigmoid x) =
      Complex.exp (I * (q : ℂ) * (x : ℂ)) * ((2 * Real.cosh (x / 2))⁻¹ : ℝ) := by
    rw [det, abs_of_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _)))]
    exact sigmoid_beta_density q x
  rw [← beta_half, betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  simp_rw [show ∀ t : ℝ, (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by intro t; push_cast; rfl]
  change _ = ∫ u in Ioo (0:ℝ) 1, G u
  rw [jac]
  exact integral_congr_ae (.of_forall fun x => (applyJac x).symm)

end PhaseDiagram


open MeasureTheory

namespace PhaseDiagram

/-- The two scalar clauses of phase-diagram Lemma 1, using exactly the Fourier
transform convention of PaperLib's `Real.integral_cexp_neg_I_mul_div_cosh`. -/
theorem kernel_measure_of_sech_transform
    (transform : ∀ {a : ℝ}, 0 < a → ∀ ω : ℝ,
      ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) /
          Complex.cosh ((a : ℂ) * (t : ℂ)) =
        ((Real.pi / (a * Real.cosh (Real.pi * ω / (2 * a))) : ℝ) : ℂ))
    {β : ℝ} (hβ : 0 < β) :
    (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
        ((β * Real.cosh (2 * Real.pi * t / β))⁻¹ : ℝ) =
      ((2 * Real.cosh (β * ω / 4))⁻¹ : ℝ)) ∧
    (∫ t : ℝ, (β * Real.cosh (2 * Real.pi * t / β))⁻¹) = 1 / 2 := by
  let a := 2 * Real.pi / β
  have ha : 0 < a := div_pos (mul_pos (by norm_num) Real.pi_pos) hβ
  have phase (ω : ℝ) : Real.pi * -ω / (2 * a) = -(β * ω / 4) := by
    dsimp [a]
    field_simp [hβ.ne', Real.pi_ne_zero]
    ring
  have fourier (ω : ℝ) :
      ∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
          ((β * Real.cosh (2 * Real.pi * t / β))⁻¹ : ℝ) =
        ((2 * Real.cosh (β * ω / 4))⁻¹ : ℝ) := by
    calc
      _ = ∫ t : ℝ, (β⁻¹ : ℝ) *
          (Complex.exp (-Complex.I * ((-ω : ℝ) : ℂ) * (t : ℂ)) /
            Complex.cosh ((a : ℂ) * (t : ℂ))) := by
        apply integral_congr_ae
        filter_upwards with t
        rw [show 2 * Real.pi * t / β = a * t by dsimp [a]; ring]
        rw [Complex.ofReal_neg, show -Complex.I * -(ω : ℂ) * (t : ℂ) =
            Complex.I * (t : ℂ) * (ω : ℂ) by ring,
          ← Complex.ofReal_mul, ← Complex.ofReal_cosh]
        push_cast
        simp only [mul_inv_rev, div_eq_mul_inv]
        ring
      _ = _ := by
        rw [integral_const_mul, transform ha, phase, Real.cosh_neg, ← Complex.ofReal_mul]
        congr 1
        dsimp [a]
        field_simp [hβ.ne', Real.pi_ne_zero, (Real.cosh_pos _).ne']
  refine ⟨fourier, ?_⟩
  have h := fourier 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_div,
    Real.cosh_zero, mul_one, integral_complex_ofReal] at h
  rw [one_div]
  exact_mod_cast h

end PhaseDiagram


open MeasureTheory Complex

namespace PhaseDiagram

/-- The underlying PaperLib transform in the older mission toolchain, obtained
by dilation of the sigmoid/Beta integral. -/
theorem sech_transform_pinned {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) /
        Complex.cosh ((a : ℂ) * (t : ℂ)) =
      ((Real.pi / (a * Real.cosh (Real.pi * ω / (2 * a))) : ℝ) : ℂ) := by
  let q := -ω / (2*a)
  let G (x : ℝ) := Complex.exp (I * (q : ℂ) * (x : ℂ)) * ((2 * Real.cosh (x/2))⁻¹ : ℝ)
  have hg : ∫ x, G x = ((Real.pi / Real.cosh (Real.pi*q) : ℝ) : ℂ) :=
    modular_kernel_transform q
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have eqG (x : ℝ) : Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) /
      Complex.cosh ((a : ℂ) * (x : ℂ)) = (2 : ℂ) * G ((2*a)*x) := by
    dsimp [G]
    rw [show (2*a)*x/2 = a*x by ring, ← Complex.ofReal_mul, ← Complex.ofReal_cosh]
    have hp : I * (q : ℂ) * (((2*a)*x : ℝ) : ℂ) = -I*(ω : ℂ)*(x : ℂ) := by
      dsimp [q]
      push_cast
      field_simp
      <;> ring
    rw [hp]
    push_cast
    simp only [mul_inv_rev, div_eq_mul_inv]
    ring
  simp_rw [eqG]
  rw [integral_const_mul, Measure.integral_comp_mul_left, hg,
    abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) ha)), Complex.real_smul]
  have hq : Real.pi * q = -(Real.pi * ω / (2*a)) := by dsimp [q]; ring
  rw [hq, Real.cosh_neg]
  push_cast
  field_simp

/-- The two scalar clauses of the mission's Lemma 1, with no external
theorem hypotheses. -/
theorem kernel_measure_pinned {β : ℝ} (hβ : 0 < β) :
    (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
        ((β * Real.cosh (2 * Real.pi * t / β))⁻¹ : ℝ) =
      ((2 * Real.cosh (β * ω / 4))⁻¹ : ℝ)) ∧
    (∫ t : ℝ, (β * Real.cosh (2 * Real.pi * t / β))⁻¹) = 1 / 2 :=
  kernel_measure_of_sech_transform sech_transform_pinned hβ

end PhaseDiagram

open MeasureTheory
theorem solution {β : ℝ} (hβ : 0 < β) :
    (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) *
        ((β * Real.cosh (2 * Real.pi * t / β))⁻¹ : ℝ) =
      ((2 * Real.cosh (β * ω / 4))⁻¹ : ℝ)) ∧
    (∫ t : ℝ, (β * Real.cosh (2 * Real.pi * t / β))⁻¹) = 1 / 2 :=
  PhaseDiagram.kernel_measure_pinned hβ
