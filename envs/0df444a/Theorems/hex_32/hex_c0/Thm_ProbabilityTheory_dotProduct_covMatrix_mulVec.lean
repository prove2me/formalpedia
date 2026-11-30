-- Prove2me | Theorems.hex_32.hex_c0.Thm_ProbabilityTheory_dotProduct_covMatrix_mulVec
-- name    : ProbabilityTheory.dotProduct_covMatrix_mulVec
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:27:11.852883+00:00
-- url     : https://prove2.me/theorems/32c0321b-6437-581c-9a3e-e03852fdd5a4
-- title:
--   Probability Theory: dot Product cov Matrix mul Vec
-- statement:
--   The source theorem `ProbabilityTheory.dotProduct_covMatrix_mulVec` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/CovMatrix.lean#L79-L85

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

theorem ProbabilityTheory.dotProduct_covMatrix_mulVec (x y : Fin (Module.finrank ℝ E) → ℝ) :
    x ⬝ᵥ (covMatrix μ).mulVec y =
      covarianceBilin μ (∑ j, x j • stdOrthonormalBasis ℝ E j)
        (∑ j, y j • stdOrthonormalBasis ℝ E j) := by sorry
