-- Prove2me | Theorems.hex_22.hex_d4.Thm_ProbabilityTheory_finIdx_lt_of_lt
-- name    : ProbabilityTheory.finIdx_lt_of_lt
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:30:56.44096+00:00
-- url     : https://prove2.me/theorems/22d4664e-6877-4d1b-b042-8b01dce6fdc9
-- title:
--   Probability Theory: fin Idx lt of lt
-- statement:
--   The source theorem `ProbabilityTheory.finIdx_lt_of_lt` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L41-L43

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

theorem ProbabilityTheory.finIdx_lt_of_lt (hkl : k < l) (hl : l < #F) : finIdx F t k < finIdx F t l := by sorry
