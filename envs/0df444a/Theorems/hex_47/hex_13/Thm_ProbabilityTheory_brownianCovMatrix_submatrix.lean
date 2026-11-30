-- Prove2me | Theorems.hex_47.hex_13.Thm_ProbabilityTheory_brownianCovMatrix_submatrix
-- name    : ProbabilityTheory.brownianCovMatrix_submatrix
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:25:34.532201+00:00
-- url     : https://prove2.me/theorems/4713113c-2f64-4b81-b04d-88b74357f7a6
-- title:
--   Probability Theory: brownian Cov Matrix submatrix
-- statement:
--   The source theorem `ProbabilityTheory.brownianCovMatrix_submatrix` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L50-L52

import Definitions.hex_10.hex_d9.Def_BrownianMotion_Gaussian_ProjectiveLimit_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Pre-Brownian motion as a projective limit

-/


open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal

namespace L2

variable {ι : Type*} [Finite ι]
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/- In an `L2` space, the matrix of intersections of pairs of sets is positive semi-definite. -/

end L2

open ProbabilityTheory

variable {ι : Type*} {d : ℕ}

theorem ProbabilityTheory.brownianCovMatrix_submatrix {I J : Finset ℝ≥0} (hJI : J ⊆ I) :
    (brownianCovMatrix I).submatrix (fun i : J ↦ ⟨i.1, hJI i.2⟩) (fun i : J ↦ ⟨i.1, hJI i.2⟩) =
    brownianCovMatrix J := by sorry
