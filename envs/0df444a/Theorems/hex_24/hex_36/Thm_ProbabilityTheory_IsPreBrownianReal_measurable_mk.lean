-- Prove2me | Theorems.hex_24.hex_36.Thm_ProbabilityTheory_IsPreBrownianReal_measurable_mk
-- name    : ProbabilityTheory.IsPreBrownianReal.measurable_mk
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:16:16.496901+00:00
-- url     : https://prove2.me/theorems/24369504-f9f3-4adc-9a09-c9405ce4330c
-- title:
--   Measurability of modified pre-Brownian coordinates
-- statement:
--   Each fixed-time random variable of the canonical modification of a real pre-Brownian process is measurable.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L130-L133

import Definitions.hex_13.hex_83.Def_BrownianMotion_Gaussian_BrownianMotion_F000_BM8fd8dc52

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


variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

@[fun_prop]
theorem ProbabilityTheory.IsPreBrownianReal.measurable_mk (h : IsPreBrownianReal X P) (t : ℝ≥0) :
    Measurable (h.mk X t) := by sorry
