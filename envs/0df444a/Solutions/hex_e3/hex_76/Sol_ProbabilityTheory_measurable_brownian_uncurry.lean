-- Prove2me | solution 1 for ProbabilityTheory.measurable_brownian_uncurry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:29:08.722131+00:00
-- url     : https://prove2.me/submissions/78e521e3-2dd2-4523-b63b-a7cc595aee20

import Theorems.hex_e9.hex_ac.Thm_ProbabilityTheory_continuous_brownian
import Theorems.hex_2d.hex_c7.Thm_ProbabilityTheory_hasLaw_brownian_sub
import Theorems.hex_c9.hex_02.Thm_ProbabilityTheory_measurable_brownian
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

-- for blueprint

theorem solution : Measurable brownian.uncurry :=
  measurable_uncurry_of_continuous_of_measurable continuous_brownian measurable_brownian
