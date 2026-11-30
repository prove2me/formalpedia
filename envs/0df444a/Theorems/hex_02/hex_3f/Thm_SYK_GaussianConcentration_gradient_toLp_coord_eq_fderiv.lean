-- Prove2me | Theorems.hex_02.hex_3f.Thm_SYK_GaussianConcentration_gradient_toLp_coord_eq_fderiv
-- name    : SYK.GaussianConcentration.gradient_toLp_coord_eq_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:22.110488+00:00
-- url     : https://prove2.me/theorems/023fe3cc-e8c3-554b-a0ee-316b62d5bf86
-- title:
--   Gaussian Concentration: gradient to Lp coord eq fderiv
-- statement:
--   Transferring the `i`-th gradient coordinate through the `toLp` identification: it becomes
--   the `i`-th partial derivative of the composed function on `ι → ℝ`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L519-L538
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L519-L538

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

theorem SYK.GaussianConcentration.gradient_toLp_coord_eq_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : EuclideanSpace ℝ ι → ℝ) (hg : Differentiable ℝ g) (y : ι → ℝ) (i : ι) :
    (gradient g (WithLp.toLp 2 y)) i
      = fderiv ℝ (fun z => g (WithLp.toLp 2 z)) y (Pi.single i 1) := by sorry
