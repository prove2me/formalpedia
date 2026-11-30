-- Prove2me | Theorems.hex_2d.hex_88.Thm_ProbabilityTheory_inner_toEuclideanCLM
-- name    : ProbabilityTheory.inner_toEuclideanCLM
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:35:03.80483+00:00
-- url     : https://prove2.me/theorems/2d88e842-c2ff-5938-bcf3-113b726a26e8
-- title:
--   Probability Theory: inner to Euclidean CLM
-- statement:
--   The source theorem `ProbabilityTheory.inner_toEuclideanCLM` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/MultivariateGaussian.lean#L36-L50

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

theorem ProbabilityTheory.inner_toEuclideanCLM (x y : EuclideanSpace ℝ ι) :
    ⟪x, toEuclideanCLM (𝕜 := ℝ) S y⟫
      = (EuclideanSpace.basisFun ι ℝ).toBasis.repr x ⬝ᵥ S
        *ᵥ (EuclideanSpace.basisFun ι ℝ).toBasis.repr y := by sorry
