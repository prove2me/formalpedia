-- Prove2me | Theorems.hex_21.hex_a3.Thm_komlos_L1
-- name    : komlos_L1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:10.182807+00:00
-- url     : https://prove2.me/theorems/21a30b5e-7af2-57a8-a57b-090c2bd36112
-- title:
--   komlos L1
-- statement:
--   The source theorem `komlos_L1` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L499-L553

import Definitions.hex_a5.hex_83.Def_BrownianMotion_StochasticIntegral_Komlos_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/


variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module


variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

theorem komlos_L1 {f : ℕ → Ω → E} {P : Measure Ω}
    [IsFiniteMeasure P] (hf : UniformIntegrable f 1 P) :
    ∃ (g : ℕ → Ω → E) (glim : Ω → E), MemLp glim 1 P ∧
      (∀ n, g n ∈ convexHull ℝ (Set.range fun m ↦ f (n + m))) ∧
      Tendsto (fun n ↦ eLpNorm (g n - glim) 1 P) atTop (𝓝 0) := by sorry
