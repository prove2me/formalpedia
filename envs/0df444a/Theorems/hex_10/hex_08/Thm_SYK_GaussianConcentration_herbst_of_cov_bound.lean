-- Prove2me | Theorems.hex_10.hex_08.Thm_SYK_GaussianConcentration_herbst_of_cov_bound
-- name    : SYK.GaussianConcentration.herbst_of_cov_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:18.895084+00:00
-- url     : https://prove2.me/theorems/10084de4-96b5-5b86-b8a0-41a5a6910a51
-- title:
--   Gaussian Concentration: herbst of cov bound
-- statement:
--   **Herbst's argument, assembly step.**  Given the sharp Gaussian covariance bound
--   `|∫ F e^{sF} - (∫ F)(∫ e^{sF})| ≤ L² |s| ∫ e^{sF}` for every `s`, the centered function
--   `F - ∫ F` has a sub-Gaussian moment-generating function with parameter `L²`.
--
--   The cumulant generating function `Φ = cgf F μ` is analytic (hence differentiable) on all of
--   `ℝ` since every exponential moment is finite; it satisfies `Φ 0 = 0` and
--   `Φ'(s) = (∫ F e^{sF}) / ∫ e^{sF}`.  The covariance bound gives `|Φ'(s) - ∫ F| ≤ L² |s|`, and
--   `quadratic_bound_of_deriv_sub_le` yields `Φ t ≤ (∫ F) t + L² t² / 2`, which is exactly the
--   claimed bound after unfolding `mgf (F - ∫ F) μ t = exp (Φ t - t ∫ F)`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L196-L244
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L196-L244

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

theorem SYK.GaussianConcentration.herbst_of_cov_bound {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ)
    (hLip : LipschitzWith L.toNNReal F)
    (hcov : ∀ s : ℝ,
      |(∫ x, F x * Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι)
          - (∫ x, F x ∂standardGaussianMeasureOnEuclidean ι)
            * (∫ x, Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι)|
        ≤ L ^ 2 * |s| * (∫ x, Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι))
    (t : ℝ) :
    mgf (fun x => F x - ∫ y, F y ∂standardGaussianMeasureOnEuclidean ι)
        (standardGaussianMeasureOnEuclidean ι) t ≤
      Real.exp (L ^ 2 * t ^ 2 / 2) := by sorry
