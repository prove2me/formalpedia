-- Prove2me | Theorems.hex_3f.hex_a2.Thm_exists_stdSimplex_of_mem_convexTail_reindexed
-- name    : exists_stdSimplex_of_mem_convexTail_reindexed
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:16.476082+00:00
-- url     : https://prove2.me/theorems/3fa24c5a-601a-4833-96b7-d6a79c1490dc
-- title:
--   exists std Simplex of mem convex Tail reindexed
-- statement:
--   The source theorem `exists_stdSimplex_of_mem_convexTail_reindexed` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L172-L195

import Definitions.hex_36.hex_cf.Def_BrownianMotion_StochasticIntegral_Komlos_F000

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


variable [AddCommGroup E] [Module ℝ E]

theorem exists_stdSimplex_of_mem_convexTail_reindexed {x g : ℕ → E} (hg : g ∈ convexTail x) (n : ℕ) :
  ∃ w : StdSimplex ℝ ℕ, g n = w.weights.sum (fun i wi ↦ wi • x i) ∧ ∀ m < n, w.weights m = 0 := by sorry
