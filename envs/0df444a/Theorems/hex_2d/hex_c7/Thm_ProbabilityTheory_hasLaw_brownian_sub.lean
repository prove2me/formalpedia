-- Prove2me | Theorems.hex_2d.hex_c7.Thm_ProbabilityTheory_hasLaw_brownian_sub
-- name    : ProbabilityTheory.hasLaw_brownian_sub
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:36:14.082145+00:00
-- url     : https://prove2.me/theorems/2dc7ef14-7a99-5819-a0d4-2ecda78702a3
-- title:
--   Normal increment distribution of Brownian motion
-- statement:
--   The difference of canonical Brownian coordinates at times $s$ and $t$ is centred normal with variance $|s-t|$.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L463-L465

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

theorem ProbabilityTheory.hasLaw_brownian_sub {s t : ℝ≥0} :
    HasLaw (brownian s - brownian t) (gaussianReal 0 (nndist s t)) gaussianLimit := by sorry
