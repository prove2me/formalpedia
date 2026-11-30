-- Prove2me | Theorems.hex_30.hex_0c.Thm_ProbabilityTheory_covarianceBilin_eq_dotProduct_covMatrix_mulVec
-- name    : ProbabilityTheory.covarianceBilin_eq_dotProduct_covMatrix_mulVec
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:27:18.609067+00:00
-- url     : https://prove2.me/theorems/300c567d-79b9-4cdc-a218-1ff3a02a2576
-- title:
--   Probability Theory: covariance Bilin eq dot Product cov Matrix mul Vec
-- statement:
--   The source theorem `ProbabilityTheory.covarianceBilin_eq_dotProduct_covMatrix_mulVec` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/CovMatrix.lean#L87-L92

import Definitions.hex_15.hex_c9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F002
import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covariance matrix

-/


open MeasureTheory InnerProductSpace NormedSpace WithLp
open scoped ENNReal NNReal Matrix

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

variable [FiniteDimensional ℝ E]

theorem ProbabilityTheory.covarianceBilin_eq_dotProduct_covMatrix_mulVec (x y : E) :
    covarianceBilin μ x y =
      ((stdOrthonormalBasis ℝ E).repr x) ⬝ᵥ
        ((covMatrix μ).mulVec ((stdOrthonormalBasis ℝ E).repr y)) := by sorry
