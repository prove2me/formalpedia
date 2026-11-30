-- Prove2me | Theorems.hex_01.hex_de.Thm_SYK_GaussianConcentration_rotation_measurePreserving
-- name    : SYK.GaussianConcentration.rotation_measurePreserving
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:05:04.161574+00:00
-- url     : https://prove2.me/theorems/01de9c05-39f4-51e8-a144-983fe57e8ecb
-- title:
--   Gaussian Concentration: rotation measure Preserving
-- statement:
--   The rotation `(a,b) ↦ (cos θ • a + sin θ • b, -(sin θ • a) + cos θ • b)` preserves the
--   product standard Gaussian measure.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Smooth.lean#L188-L199
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Smooth.lean#L188-L199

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

theorem SYK.GaussianConcentration.rotation_measurePreserving (θ : ℝ) :
    MeasurePreserving (ContinuousLinearMap.rotation θ)
      ((standardGaussianMeasureOnEuclidean ι).prod (standardGaussianMeasureOnEuclidean ι))
      ((standardGaussianMeasureOnEuclidean ι).prod (standardGaussianMeasureOnEuclidean ι)) := by sorry
