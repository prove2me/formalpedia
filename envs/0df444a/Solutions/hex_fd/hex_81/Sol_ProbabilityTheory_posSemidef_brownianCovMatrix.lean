-- Prove2me | solution 1 for ProbabilityTheory.posSemidef_brownianCovMatrix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:50:22.071044+00:00
-- url     : https://prove2.me/submissions/832c4b6c-5fe8-456c-9b84-e2fd7b9c70bc

import Definitions.hex_c2.hex_ed.Def_SourceProof_ba1aa8bb37ed23a1386fc2b1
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

theorem solution (I : Finset ℝ≥0) :
    (brownianCovMatrix I).PosSemidef := by
  first
  | exact Prove2MeSourceProof.h_ba1aa8bb37ed23a1386fc2b1
  | apply Prove2MeSourceProof.h_ba1aa8bb37ed23a1386fc2b1 <;> assumption
