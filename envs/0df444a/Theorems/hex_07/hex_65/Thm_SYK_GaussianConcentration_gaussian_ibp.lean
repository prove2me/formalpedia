-- Prove2me | Theorems.hex_07.hex_65.Thm_SYK_GaussianConcentration_gaussian_ibp
-- name    : SYK.GaussianConcentration.gaussian_ibp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:04:59.254241+00:00
-- url     : https://prove2.me/theorems/0765b2b1-d95f-52cb-b677-4cd715ba6831
-- title:
--   Gaussian Concentration: gaussian ibp
-- statement:
--   **`n`-dimensional Gaussian integration by parts.**  For a `C¹` function `g` on
--   `EuclideanSpace ℝ ι` whose value and gradient grow no faster than `C e^{c‖w‖}`, and any fixed
--   vector `v`, integration against the standard Gaussian satisfies
--   `∫ ⟪v, w⟫ g w = ∫ ⟪v, ∇g w⟫`.  This is the tensorization of the one-dimensional Stein
--   identity `gaussianReal_stein` over the coordinates (Fubini for the product measure).
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Smooth.lean#L108-L144
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Smooth.lean#L108-L144

module
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Probability.Distributions.Fernique
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Definitions.hex_c2.hex_a6.Def_SYK_Probability_GaussianConcentration_Smooth
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open intervalIntegral
open SYK SYK.GaussianConcentration
variable {ι : Type*} [Fintype ι]

theorem SYK.GaussianConcentration.gaussian_ibp {ι : Type*} [Fintype ι] (g : EuclideanSpace ℝ ι → ℝ)
    (v : EuclideanSpace ℝ ι) (hg : ContDiff ℝ 1 g)
    (C c : ℝ) (hgb : ∀ w, |g w| ≤ C * Real.exp (c * ‖w‖))
    (hgradb : ∀ w, ‖gradient g w‖ ≤ C * Real.exp (c * ‖w‖)) :
    ∫ w, (inner ℝ v w) * g w ∂(standardGaussianMeasureOnEuclidean ι)
      = ∫ w, (inner ℝ v (gradient g w)) ∂(standardGaussianMeasureOnEuclidean ι) := by sorry
