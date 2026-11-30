-- Prove2me | Theorems.hex_22.hex_b1.Thm_SYK_GaussianConcentration_integrable_exp_smul_lipschitz
-- name    : SYK.GaussianConcentration.integrable_exp_smul_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:58:36.78154+00:00
-- url     : https://prove2.me/theorems/22b19198-bbf8-5204-913a-3c446e2c72ed
-- title:
--   Gaussian Concentration: integrable exp smul lipschitz
-- statement:
--   Every real exponential of a Lipschitz function is Gaussian integrable.
--   The growth bound uses `L.toNNReal`, so no positivity assumption on `L` is needed.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L148-L173
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/StandardGaussian.lean#L148-L173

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

theorem SYK.GaussianConcentration.integrable_exp_smul_lipschitz {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ)
    (hLip : LipschitzWith L.toNNReal F) (s : ℝ) :
    Integrable (fun x => Real.exp (s * F x)) (standardGaussianMeasureOnEuclidean ι) := by sorry
