-- Prove2me | solution 2 for JRCurvedQFT.SharpTime.eq_4_11
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:15:01.460257+00:00
-- url     : https://prove2.me/submissions/c41e1e63-38da-405f-ae07-8e5282d84776

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open scoped Manifold ContDiff ENNReal Topology
open Bundle MeasureTheory
namespace JRCurvedQFT.SharpTime

/-- **Eq. (4.11).** For `λ > 0` and real `τ`, `∫_ℝ e^{iEτ} / (E² + λ²) dE = π e^{−|τ|λ} / λ`.

Jaffe, Ritter, *Quantum Field Theory on Curved Backgrounds. I. The Euclidean Functional Integral*, arXiv:hep-th/0609003v1, proof of Theorem 4.3, Eq. (4.11), p. 24: "For λ > 0, ∫ e^{iEτ}/(E² + λ²) dE =
πe^{−|τ|λ}/λ."

**Formalization Note** The integral is the Bochner integral over `E ∈ ℝ` of a complex function
(absolutely integrable). -/
theorem _root_.solution (lam : ℝ) (hlam : 0 < lam) (τ : ℝ) :
    ∫ E : ℝ, Complex.exp (Complex.I * E * τ) / ((E : ℂ) ^ 2 + (lam : ℂ) ^ 2)
      = (Real.pi * Real.exp (-(|τ| * lam)) / lam : ℝ)  := by
  set f : ℝ → ℂ := fun t => ((Real.exp (-(lam * |t|)) : ℝ) : ℂ) with hf
  have fc : Continuous f := Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg)
  have fneg : ∀ t ∈ Set.Iic (0:ℝ), f t = ((Real.exp (lam * t) : ℝ) : ℂ) := by
    intro t ht
    simp only [hf]
    rw [abs_of_nonpos ht]; congr 2; ring
  have fpos : ∀ t ∈ Set.Ioi (0:ℝ), f t = ((Real.exp (-lam * t) : ℝ) : ℂ) := by
    intro t ht
    simp only [hf]
    rw [abs_of_pos ht]; congr 2; ring
  have fint : MeasureTheory.Integrable f := by
    have h1 : MeasureTheory.IntegrableOn f (Set.Iic 0) :=
      MeasureTheory.IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hlam 0).ofReal) (fun t ht => (fneg t ht).symm) measurableSet_Iic
    have h2 : MeasureTheory.IntegrableOn f (Set.Ioi 0) :=
      MeasureTheory.IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hlam) 0).ofReal) (fun t ht => (fpos t ht).symm) measurableSet_Ioi
    have := h1.union h2
    rwa [Set.Iic_union_Ioi, MeasureTheory.integrableOn_univ] at this
  have ft : ∀ ξ : ℝ, FourierTransform.fourier f ξ = ((2 * lam / (lam ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
    intro ξ
    rw [Real.fourier_eq']
    set a : ℂ := (lam : ℂ) - 2 * Real.pi * ξ * Complex.I with ha
    set c : ℂ := -(lam : ℂ) - 2 * Real.pi * ξ * Complex.I with hc
    have are : 0 < a.re := by simp [ha, hlam]
    have cre : c.re < 0 := by simp [hc, hlam]
    have g1 : ∀ t ∈ Set.Iic (0:ℝ), Complex.exp (((-2 * Real.pi * inner ℝ t ξ : ℝ) : ℂ) * Complex.I) • f t = Complex.exp (a * t) := by
      intro t ht
      rw [fneg t ht, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [ha, RCLike.inner_apply, conj_trivial]
      push_cast; ring
    have g2 : ∀ t ∈ Set.Ioi (0:ℝ), Complex.exp (((-2 * Real.pi * inner ℝ t ξ : ℝ) : ℂ) * Complex.I) • f t = Complex.exp (c * t) := by
      intro t ht
      rw [fpos t ht, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [hc, RCLike.inner_apply, conj_trivial]
      push_cast; ring
    have i1 : MeasureTheory.IntegrableOn (fun t : ℝ => Complex.exp (((-2 * Real.pi * inner ℝ t ξ : ℝ) : ℂ) * Complex.I) • f t) (Set.Iic 0) :=
      MeasureTheory.IntegrableOn.congr_fun (integrableOn_exp_mul_complex_Iic are 0) (fun t ht => (g1 t ht).symm) measurableSet_Iic
    have i2 : MeasureTheory.IntegrableOn (fun t : ℝ => Complex.exp (((-2 * Real.pi * inner ℝ t ξ : ℝ) : ℂ) * Complex.I) • f t) (Set.Ioi 0) :=
      MeasureTheory.IntegrableOn.congr_fun (integrableOn_exp_mul_complex_Ioi cre 0) (fun t ht => (g2 t ht).symm) measurableSet_Ioi
    rw [← intervalIntegral.integral_Iic_add_Ioi i1 i2, MeasureTheory.setIntegral_congr_fun measurableSet_Iic g1,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi g2, integral_exp_mul_complex_Iic are, integral_exp_mul_complex_Ioi cre]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have a0 : a ≠ 0 := fun h => by rw [h] at are; simp at are
    have c0 : c ≠ 0 := fun h => by rw [h] at cre; simp at cre
    have den : (lam : ℂ) ^ 2 + (2 * Real.pi * ξ) ^ 2 ≠ 0 := by
      have : (0:ℝ) < lam ^ 2 + (2 * Real.pi * ξ) ^ 2 := by positivity
      exact_mod_cast this.ne'
    have prod : a * (-c) = (lam : ℂ) ^ 2 + (2 * Real.pi * ξ) ^ 2 := by
      simp only [ha, hc]
      linear_combination (-(4 * (Real.pi:ℂ) ^ 2 * (ξ:ℂ) ^ 2)) * Complex.I_sq
    have sum : -c + a = 2 * lam := by simp only [ha, hc]; ring
    push_cast
    rw [← prod, ← sum]
    have c0' : -c ≠ 0 := neg_ne_zero.2 c0
    have e : -1 / c = 1 / (-c) := by rw [div_neg, neg_div]
    rw [e, div_add_div _ _ a0 c0', one_mul, mul_one]
  have gint : MeasureTheory.Integrable (fun ξ : ℝ => ((2 * lam / (lam ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ)) := by
    refine MeasureTheory.Integrable.ofReal ?_
    have base : MeasureTheory.Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
    have k : (2 * Real.pi / lam) ≠ 0 := by positivity
    have h := (base.comp_mul_left' k).const_mul (2 / lam)
    refine h.congr (Filter.Eventually.of_forall (fun ξ => ?_))
    simp only
    have d0 : lam ^ 2 + (2 * Real.pi * ξ) ^ 2 ≠ 0 := by positivity
    have l0 : lam ≠ 0 := hlam.ne'
    have e : 1 + (2 * Real.pi / lam * ξ) ^ 2 = (lam ^ 2 + (2 * Real.pi * ξ) ^ 2) / lam ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 l0), add_mul, one_mul]
      congr 1
      rw [← mul_pow]
      congr 1
      rw [mul_right_comm, div_mul_cancel₀ _ l0]
    rw [e, inv_div, div_mul_div_comm]
    show 2 * lam ^ 2 / (lam * (lam ^ 2 + (2 * Real.pi * ξ) ^ 2))
      = (2 * lam) * (lam ^ 2 + (2 * Real.pi * ξ) ^ 2)⁻¹
    rw [pow_two lam, ← mul_assoc 2, mul_comm lam (lam * lam + (2 * Real.pi * ξ) ^ 2),
      mul_div_mul_right _ _ l0, div_eq_mul_inv]
  have Fint : MeasureTheory.Integrable (FourierTransform.fourier f) := by
    refine gint.congr (Filter.Eventually.of_forall (fun ξ => (ft ξ).symm))
  have inv : FourierTransformInv.fourierInv (FourierTransform.fourier f) τ = f τ :=
    congrFun (fc.fourierInv_fourier_eq fint Fint) τ
  rw [Real.fourierInv_eq'] at inv
  set H : ℝ → ℂ := fun E => Complex.exp (Complex.I * E * τ) / ((E : ℂ) ^ 2 + (lam : ℂ) ^ 2) with hH
  have rw1 : (fun v : ℝ => Complex.exp (((2 * Real.pi * inner ℝ v τ : ℝ) : ℂ) * Complex.I) • FourierTransform.fourier f v)
      = fun v => (2 * (lam:ℂ)) * H ((2 * Real.pi) * v) := by
    funext v
    rw [ft, smul_eq_mul]
    simp only [hH, RCLike.inner_apply, conj_trivial]
    have e : (((2 * Real.pi * (τ * v) : ℝ)) : ℂ) * Complex.I = Complex.I * ((2 * Real.pi * v : ℝ) : ℂ) * (τ : ℂ) := by
      push_cast; ring
    rw [e]
    push_cast
    ring
  rw [rw1, MeasureTheory.integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left, abs_inv,
    abs_of_pos Real.two_pi_pos, Complex.real_smul] at inv
  have target : (∫ E : ℝ, H E) = ((Real.pi * Real.exp (-(|τ| * lam)) / lam : ℝ) : ℂ) := by
    have h2 : (2 * (lam:ℂ)) * ((((2 * Real.pi)⁻¹ : ℝ)) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hlam.ne')) ?_
      have : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
      exact_mod_cast this
    refine mul_left_cancel₀ h2 ?_
    rw [mul_assoc, inv]
    simp only [hf]
    rw [mul_comm lam |τ|]
    have : (lam:ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
    have : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  exact target


end JRCurvedQFT.SharpTime

