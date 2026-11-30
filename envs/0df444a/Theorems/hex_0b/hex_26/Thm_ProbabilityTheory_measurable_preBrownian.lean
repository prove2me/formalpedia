-- Prove2me | Theorems.hex_0b.hex_26.Thm_ProbabilityTheory_measurable_preBrownian
-- name    : ProbabilityTheory.measurable_preBrownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:55:59.390664+00:00
-- url     : https://prove2.me/theorems/0b265d23-c864-490e-84c4-f15e15f5ae12
-- title:
--   Measurable coordinates of canonical pre-Brownian motion
-- statement:
--   Each coordinate of the canonical pre-Brownian process is measurable.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L366-L369

import Definitions.hex_45.hex_7a.Def_BrownianMotion_Gaussian_BrownianMotion_F002_BM8fd8dc52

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

@[fun_prop]
theorem ProbabilityTheory.measurable_preBrownian (t : ℝ≥0) : Measurable (preBrownian t) := by sorry
