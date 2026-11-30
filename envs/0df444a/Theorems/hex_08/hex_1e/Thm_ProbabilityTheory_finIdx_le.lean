-- Prove2me | Theorems.hex_08.hex_1e.Thm_ProbabilityTheory_finIdx_le
-- name    : ProbabilityTheory.finIdx_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:30:26.350053+00:00
-- url     : https://prove2.me/theorems/081ec335-d960-58aa-816b-4a7aea426057
-- title:
--   Probability Theory: fin Idx le
-- statement:
--   The source theorem `ProbabilityTheory.finIdx_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L39-L39

import Definitions.hex_da.hex_1b.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran, Rémy Degenne
-/

/-! # Maximal inequality for real quasimartingales -/


open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {i : ι}



variable {F : Finset ι} {t : ι} {k l : ℕ}

theorem ProbabilityTheory.finIdx_le (hF : ∀ s ∈ F, s ≤ t) (k : ℕ) : finIdx F t k ≤ t := by sorry
