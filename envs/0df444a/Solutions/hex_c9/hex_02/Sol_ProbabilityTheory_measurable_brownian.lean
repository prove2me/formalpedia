-- Prove2me | solution 1 for ProbabilityTheory.measurable_brownian
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:48:16.149315+00:00
-- url     : https://prove2.me/submissions/283e00ad-7f75-4c24-8558-a6b24447c7de

import Definitions.hex_8c.hex_88.Def_SourceProof_e95e8e626a4f88c77ca80590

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

@[fun_prop]
theorem solution (t : ℝ≥0) : Measurable (brownian t) := by
  first
  | exact Prove2MeSourceProof.h_e95e8e626a4f88c77ca80590
  | apply Prove2MeSourceProof.h_e95e8e626a4f88c77ca80590 <;> assumption

