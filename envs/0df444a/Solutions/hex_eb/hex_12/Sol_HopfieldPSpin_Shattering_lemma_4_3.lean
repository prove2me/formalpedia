-- Prove2me | solution 1 for HopfieldPSpin.Shattering.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:42:55.950497+00:00
-- url     : https://prove2.me/submissions/deb4a19c-f5c9-4568-9249-99dbfe0f1fb3

import Mathlib
import Definitions.hex_9e.hex_8c.Def_HopfieldPSpin_Shattering_Model

open MeasureTheory ProbabilityTheory

namespace HopfieldPSpin.Shattering.L43

lemma integrable_rad (f : ℝ → ℝ) : Integrable f rademacherMeasure := by
  unfold rademacherMeasure
  refine Integrable.smul_measure ?_ (by simp)
  exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

lemma integral_rad_exp (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂rademacherMeasure = Real.cosh t := by
  unfold rademacherMeasure
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac, Real.cosh_eq]
  simp
  ring

lemma inner_eq (n : ℕ) (t : ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (t * ∑ i, z i))
        ∂(Measure.pi fun _ : Fin n => rademacherMeasure) =
      ENNReal.ofReal (Real.cosh t ^ n) := by
  have h : ∀ z : Fin n → ℝ, Real.exp (t * ∑ i, z i) = ∏ i, Real.exp (t * z i) := by
    intro z; rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun (_ : Fin n) x => Real.exp (t * x)) (fun _ => integrable_rad _))
    (ae_of_all _ fun z => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
  rw [integral_fintype_prod_eq_pow (fun x => Real.exp (t * x)), integral_rad_exp]
  simp

lemma gauss_point (s : ℝ) :
    ENNReal.ofReal (Real.exp (s ^ 2 / 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp (s * g)) ∂(gaussianReal 0 1) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal s)
    (ae_of_all _ fun g => (Real.exp_pos _).le)]
  have := mgf_gaussianReal (μ := 0) (v := 1) (p := gaussianReal 0 1) (X := id) (by simp) s
  simp only [mgf, id] at this
  rw [this]
  simp

lemma gauss_final (γ : ℝ) (hγ : γ < 1 / 2) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (γ * g ^ 2)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal ((1 - 2 * γ) ^ (-(1 / 2 : ℝ))) := by
  have hb : 0 < 1 / 2 - γ := by linarith
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF _ _) (by fun_prop)]
  have h : ∀ x : ℝ, (gaussianPDF 0 1 * fun g => ENNReal.ofReal (Real.exp (γ * g ^ 2))) x =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - γ) * x ^ 2)) := by
    intro x
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 3
    · simp
    · push_cast; ring
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_neg_mul_sq hb).const_mul _) (ae_of_all _ fun x => by positivity),
    integral_const_mul, integral_gaussian]
  congr 1
  have h2 : 0 < 1 - 2 * γ := by linarith
  rw [Real.rpow_neg h2.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, ← Real.sqrt_inv,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

end HopfieldPSpin.Shattering.L43

open HopfieldPSpin.Shattering HopfieldPSpin.Shattering.L43 in
theorem solution (n : ℕ) (hn : 1 ≤ n) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ : γ < 1 / 2) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (γ * n * ((1 / (n : ℝ)) * ∑ i, z i) ^ 2))
        ∂(Measure.pi fun _ : Fin n => rademacherMeasure) ≤
      ENNReal.ofReal ((1 - 2 * γ) ^ (-(1 / 2 : ℝ))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c := Real.sqrt (2 * γ / n) with hc
  have hc2 : c ^ 2 = 2 * γ / n := Real.sq_sqrt (by positivity)
  have step1 : ∀ z : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (γ * n * ((1 / (n : ℝ)) * ∑ i, z i) ^ 2)) =
        ∫⁻ g, ENNReal.ofReal (Real.exp (c * g * ∑ i, z i)) ∂(gaussianReal 0 1) := by
    intro z
    have e : γ * n * ((1 / (n : ℝ)) * ∑ i, z i) ^ 2 = (c * ∑ i, z i) ^ 2 / 2 := by
      rw [mul_pow, mul_pow, hc2]; field_simp
    rw [e, gauss_point]
    congr 1; ext g; ring_nf
  simp_rw [step1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  rw [← gauss_final γ hγ]
  refine lintegral_mono fun g => ?_
  rw [inner_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.cosh (c * g) ^ n ≤ Real.exp ((c * g) ^ 2 / 2) ^ n :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) n
    _ = Real.exp (γ * g ^ 2) := by
        rw [← Real.exp_nat_mul, mul_pow, hc2]; congr 1; field_simp
