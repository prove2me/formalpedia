-- Prove2me | Theorems.hex_44.hex_86.Thm_ProbabilityTheory_hasLaw_eval_multivariateGaussian
-- name    : ProbabilityTheory.hasLaw_eval_multivariateGaussian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:34:42.046096+00:00
-- url     : https://prove2.me/theorems/448606de-a485-4bd0-9afe-a063d705aa0e
-- title:
--   Probability Theory: has Law eval multivariate Gaussian
-- statement:
--   The source theorem `ProbabilityTheory.hasLaw_eval_multivariateGaussian` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/MultivariateGaussian.lean#L52-L59

import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Multivariate Gaussian distributions
-/


open MeasureTheory ProbabilityTheory Filter Matrix NormedSpace WithLp
open scoped ENNReal NNReal Topology RealInnerProductSpace MatrixOrder

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]
  {d : ℕ}

variable [BorelSpace E]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {hS : S.PosSemidef}

theorem ProbabilityTheory.hasLaw_eval_multivariateGaussian (hS : S.PosSemidef) {i : ι} :
    HasLaw (fun x ↦ x i) (gaussianReal (μ i) (S i i).toNNReal) (multivariateGaussian μ S) := by sorry
