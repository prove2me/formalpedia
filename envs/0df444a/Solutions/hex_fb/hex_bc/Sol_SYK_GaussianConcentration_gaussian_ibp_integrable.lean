-- Prove2me | solution 1 for SYK.GaussianConcentration.gaussian_ibp_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:04:34.141144+00:00
-- url     : https://prove2.me/submissions/fd27b01d-9a20-41fa-93e3-8a174a434efd

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Theorems.hex_a7.hex_d5.Thm_SYK_GaussianConcentration_integrable_exp_mul_norm

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution {ι : Type*} [Fintype ι] (g : EuclideanSpace ℝ ι → ℝ)
    (i : ι) (hg : ContDiff ℝ 1 g)
    (C c : ℝ) (hgb : ∀ w, |g w| ≤ C * Real.exp (c * ‖w‖))
    (hgradb : ∀ w, ‖gradient g w‖ ≤ C * Real.exp (c * ‖w‖)) :
    Integrable (fun w => w i * g w) (standardGaussianMeasureOnEuclidean ι)
      ∧ Integrable (fun w => (gradient g w) i) (standardGaussianMeasureOnEuclidean ι) := by
  have hcoord (w : EuclideanSpace ℝ ι) : ‖w i‖ ≤ ‖w‖ := PiLp.norm_apply_le w i
  constructor
  · have hmeas : AEStronglyMeasurable (fun w => w i * g w)
        (standardGaussianMeasureOnEuclidean ι) :=
      (by fun_prop : Continuous (fun w : EuclideanSpace ℝ ι => w i)).aestronglyMeasurable.mul
        hg.continuous.aestronglyMeasurable
    refine ((integrable_exp_mul_norm (c + 1)).const_mul |C|).mono' hmeas ?_
    filter_upwards [] with w
    have hgrowth : ‖g w‖ ≤ |C| * Real.exp (c * ‖w‖) := by
      rw [Real.norm_eq_abs]
      exact (hgb w).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _))
    have hnorm_exp : ‖w‖ ≤ Real.exp ‖w‖ := by
      linarith [Real.add_one_le_exp ‖w‖]
    calc
      ‖w i * g w‖ = ‖w i‖ * ‖g w‖ := norm_mul _ _
      _ ≤ ‖w‖ * (|C| * Real.exp (c * ‖w‖)) :=
        mul_le_mul (hcoord w) hgrowth (norm_nonneg _) (norm_nonneg _)
      _ ≤ Real.exp ‖w‖ * (|C| * Real.exp (c * ‖w‖)) :=
        mul_le_mul_of_nonneg_right hnorm_exp (by positivity)
      _ = |C| * Real.exp ((c + 1) * ‖w‖) := by
        rw [add_mul, one_mul, Real.exp_add]
        ring
  · have hgrad_cont : Continuous (gradient g) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp
        (hg.continuous_fderiv one_ne_zero)
    refine ((integrable_exp_mul_norm c).const_mul C).mono' (by fun_prop) ?_
    exact Filter.Eventually.of_forall fun w =>
      (PiLp.norm_apply_le (gradient g w) i).trans (hgradb w)
end SYK.GaussianConcentration
