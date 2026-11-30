-- Prove2me | solution 1 for ProbabilityTheory.hasLaw_restrict_preBrownian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:27:37.957342+00:00
-- url     : https://prove2.me/submissions/90d30fcd-c1d0-42fc-a790-6b98fe022698

import Theorems.hex_e4.hex_40.Thm_ProbabilityTheory_isGaussianProcess_preBrownian
import Theorems.hex_4f.hex_04.Thm_ProbabilityTheory_isPreBrownianReal_preBrownian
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

theorem solution (I : Finset ℝ≥0) :
    HasLaw (fun ω ↦ I.restrict (preBrownian · ω)) (gaussianProjectiveFamily I) gaussianLimit :=
  isPreBrownianReal_preBrownian.hasLaw I
-- for blueprint
