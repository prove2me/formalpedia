-- Prove2me | Theorems.hex_41.hex_e2.Thm_ProbabilityTheory_hasLaw_preBrownian_sub
-- name    : ProbabilityTheory.hasLaw_preBrownian_sub
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:34:46.134461+00:00
-- url     : https://prove2.me/theorems/41e25727-51cf-52c2-8b78-00fc83ae4e4d
-- title:
--   Normal increment law of pre-Brownian motion
-- statement:
--   The difference of canonical pre-Brownian coordinates at times $s$ and $t$ is centred normal with variance $|s-t|$.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L390-L392

import Definitions.hex_45.hex_7a.Def_BrownianMotion_Gaussian_BrownianMotion_F002_BM8fd8dc52
import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003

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

theorem ProbabilityTheory.hasLaw_preBrownian_sub (s t : ℝ≥0) :
    HasLaw (preBrownian s - preBrownian t) (gaussianReal 0 (nndist s t)) gaussianLimit := by sorry
