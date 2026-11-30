-- Prove2me | Theorems.hex_05.hex_c6.Thm_ProbabilityTheory_IsPreBrownianReal_memHolder_mk
-- name    : ProbabilityTheory.IsPreBrownianReal.memHolder_mk
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:16:14.158666+00:00
-- url     : https://prove2.me/theorems/05c6b8df-dd63-463e-adf0-61a89c8e0c36
-- title:
--   Local Hölder regularity of the canonical modification
-- statement:
--   For each path and time, the canonical modification of a pre-Brownian process is locally Hölder continuous of every order $\beta$ with $0<\beta<1/2$.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L107-L128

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

theorem ProbabilityTheory.IsPreBrownianReal.memHolder_mk (h : IsPreBrownianReal X P) (ω : Ω) (t : ℝ≥0) (β : ℝ≥0)
    (hβ_pos : 0 < β) (hβ_lt : β < 2⁻¹) :
    ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (h.mk X · ω) U := by sorry
