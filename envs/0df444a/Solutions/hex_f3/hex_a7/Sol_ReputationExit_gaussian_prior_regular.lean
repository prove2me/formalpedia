-- Prove2me | solution 1 for ReputationExit.gaussian_prior_regular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:00:54.717784+00:00
-- url     : https://prove2.me/submissions/44a63014-fc23-416e-83b3-12a28c6d8b88

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

namespace ReputationExit.T8

open Real ProbabilityTheory NNReal

lemma mul_exp_neg_le (s : ℝ) (_hs : 0 ≤ s) : s * Real.exp (-s) ≤ 1 := by
  have h1 : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
  have h2 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-s) := Real.exp_pos _
  nlinarith

lemma abs_mul_gauss_le {v : ℝ} (hv : 0 < v) (z : ℝ) :
    |z| * Real.exp (-z ^ 2 / (2 * v)) ≤ 1 + 2 * v := by
  have hE := Real.exp_pos (-z ^ 2 / (2 * v))
  have hE1 : Real.exp (-z ^ 2 / (2 * v)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
  have hz : |z| ≤ 1 + z ^ 2 := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  have hs := mul_exp_neg_le (z ^ 2 / (2 * v)) (by positivity)
  rw [neg_div] at hE hE1 ⊢
  have e : z ^ 2 * Real.exp (-(z ^ 2 / (2 * v))) =
      2 * v * (z ^ 2 / (2 * v) * Real.exp (-(z ^ 2 / (2 * v)))) := by
    field_simp
  calc |z| * Real.exp (-(z ^ 2 / (2 * v))) ≤ (1 + z ^ 2) * Real.exp (-(z ^ 2 / (2 * v))) :=
        mul_le_mul_of_nonneg_right hz hE.le
    _ = Real.exp (-(z ^ 2 / (2 * v))) + z ^ 2 * Real.exp (-(z ^ 2 / (2 * v))) := by ring
    _ ≤ 1 + 2 * v * 1 := by
        rw [e]; have := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ 2 * v); linarith
    _ = 1 + 2 * v := by ring

end ReputationExit.T8

namespace ReputationExit

open Real ProbabilityTheory NNReal

/-- **Normal priors are regular** (the normal–normal information structure of footnote 21,
p. 20): the density of `N(μ, v)`, `v > 0`, is Lipschitz, and its logarithm is strictly
differentiable at every point. -/
theorem gaussian_prior_regular_main (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∃ Lp : ℝ, ∀ s t, |gaussianPDFReal μ v s - gaussianPDFReal μ v t| ≤ Lp * |s - t|) ∧
    ∀ θ : ℝ, ∃ b : ℝ, HasStrictDerivAt (fun x => Real.log (gaussianPDFReal μ v x)) b θ := by
  have hv0 : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h => hv (NNReal.coe_eq_zero.1 h.symm))
  set A : ℝ := (√(2 * π * v))⁻¹ with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  constructor
  · refine ⟨A * ((1 + 2 * v) / v), fun s t => ?_⟩
    set f' : ℝ → ℝ := fun x =>
      A * (Real.exp (-(x - μ) ^ 2 / (2 * v)) * (-(2 * (x - μ)) / (2 * v))) with hf'
    have hd : ∀ x, HasDerivAt (gaussianPDFReal μ v) (f' x) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => -(x - μ) ^ 2 / (2 * v)) (-(2 * (x - μ)) / (2 * v)) x := by
        have h0 : HasDerivAt (fun x : ℝ => (x - μ) ^ 2) (2 * (x - μ)) x := by
          have := (hasDerivAt_pow 2 (x - μ)).comp x ((hasDerivAt_id x).sub_const μ)
          simp only [Nat.cast_ofNat, mul_one, id] at this
          norm_num at this
          exact this
        exact h0.neg.div_const (2 * (v : ℝ))
      have := (h1.exp).const_mul A
      exact this
    have hb : ∀ x, ‖f' x‖ ≤ A * ((1 + 2 * v) / v) := by
      intro x
      have e : f' x = -(A / v) * ((x - μ) * Real.exp (-(x - μ) ^ 2 / (2 * v))) := by
        simp only [hf']; field_simp
      rw [e, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (div_pos hA0 hv0),
        abs_of_pos (Real.exp_pos _)]
      have := T8.abs_mul_gauss_le hv0 (x - μ)
      have e2 : A * ((1 + 2 * v) / v) = A / v * (1 + 2 * v) := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left this (div_pos hA0 hv0).le
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := gaussianPDFReal μ v) (f' := f') (s := Set.univ) (x := t) (y := s)
      (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hb x) convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using this
  · intro θ
    have e : (fun x => Real.log (gaussianPDFReal μ v x)) =
        fun x => Real.log A + (-(x - μ) ^ 2 / (2 * v)) := by
      funext x
      rw [gaussianPDFReal, Real.log_mul hA0.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [e]
    have hc : ContDiffAt ℝ 1 (fun x : ℝ => Real.log A + (-(x - μ) ^ 2 / (2 * v))) θ := by
      fun_prop
    exact ⟨_, hc.hasStrictDerivAt one_ne_zero⟩

end ReputationExit

open ReputationExit Real ProbabilityTheory NNReal in
theorem solution (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∃ Lp : ℝ, ∀ s t, |gaussianPDFReal μ v s - gaussianPDFReal μ v t| ≤ Lp * |s - t|) ∧
    ∀ θ : ℝ, ∃ b : ℝ, HasStrictDerivAt (fun x => Real.log (gaussianPDFReal μ v x)) b θ :=
  ReputationExit.gaussian_prior_regular_main μ v hv
