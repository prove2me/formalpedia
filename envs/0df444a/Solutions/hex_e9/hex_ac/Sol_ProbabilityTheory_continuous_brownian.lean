-- Prove2me | solution 1 for ProbabilityTheory.continuous_brownian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:18:13.983378+00:00
-- url     : https://prove2.me/submissions/d9c541c4-f073-4ac4-9b61-c4d45e67e37c

import Definitions.hex_4d.hex_a4.Def_SourceProof_0129182f737e7ec760682fd7
import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/


open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

open ProbabilityTheory

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

-- for blueprint

theorem solution (ω : ℝ≥0 → ℝ) : Continuous (brownian · ω) := by
  first
  | exact Prove2MeSourceProof.h_0129182f737e7ec760682fd7
  | apply Prove2MeSourceProof.h_0129182f737e7ec760682fd7 <;> assumption
