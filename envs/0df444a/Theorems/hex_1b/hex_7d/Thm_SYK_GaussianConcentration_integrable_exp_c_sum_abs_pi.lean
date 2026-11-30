-- Prove2me | Theorems.hex_1b.hex_7d.Thm_SYK_GaussianConcentration_integrable_exp_c_sum_abs_pi
-- name    : SYK.GaussianConcentration.integrable_exp_c_sum_abs_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:56:52.881145+00:00
-- url     : https://prove2.me/theorems/1b7df1ac-7656-5090-abb1-a3aef61b0278
-- title:
--   Gaussian Concentration: integrable exp c sum abs pi
-- statement:
--   `exp (c ∑ⱼ |yⱼ|)` is integrable against the product standard Gaussian.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L350-L358
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L350-L358

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
open SYK SYK.GaussianConcentration

theorem SYK.GaussianConcentration.integrable_exp_c_sum_abs_pi {ι : Type*} [Fintype ι] (c : ℝ) :
    Integrable (fun y : ι → ℝ => Real.exp (c * ∑ j, |y j|))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by sorry
