-- Prove2me | solution 1 for ProbabilityTheory.hasLaw_restrict_gaussianLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:38:05.191634+00:00
-- url     : https://prove2.me/submissions/58402be8-60c5-48f9-b473-aa63265ffaff

import Definitions.hex_b8.hex_0a.Def_SourceProof_10ab4b675c3adea714ac2ac2
import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003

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

variable [DecidableEq ι]

theorem solution {I : Finset ℝ≥0} :
    HasLaw I.restrict (gaussianProjectiveFamily I) gaussianLimit := by
  first
  | exact Prove2MeSourceProof.h_10ab4b675c3adea714ac2ac2
  | apply Prove2MeSourceProof.h_10ab4b675c3adea714ac2ac2 <;> assumption
