-- Prove2me | Theorems.hex_1a.hex_51.Thm_ProbabilityTheory_preimage_iSup
-- name    : ProbabilityTheory.preimage_iSup
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:09:06.795757+00:00
-- url     : https://prove2.me/theorems/1a5113af-e5a2-43ac-8d33-3294b8ea95c8
-- title:
--   Probability Theory: preimage i Sup
-- statement:
--   The source theorem `ProbabilityTheory.preimage_iSup` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobLp.lean#L327-L330

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Adapted

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

/-! # Doob's Lᵖ inequality

-/


open MeasureTheory Filter Finset Function TopologicalSpace
open scoped ENNReal NNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {Y : ι → Ω → ℝ} [IsFiniteMeasure P]

section Countable

-- TODO: Mathlib version uses `ε • (P ...) ≤ ENNReal.ofReal (∫ ω in ..., ... ∂P)`
-- which should be changed to `ε • (P.real ...) ≤ ∫ ω in ..., ... ∂P`,
-- using the more recent `Measure.real` API as follows:

-- NB: This might be shortended, if the mathlib result is generalized to
-- a more general discrete index space.

variable [Countable ι]

-- TODO: add this to Mathlib
attribute [aesop (rule_sets := [finiteness]) safe apply] ENNReal.nnreal_smul_ne_top

end Countable

@[simp]
theorem ProbabilityTheory.preimage_iSup {ι β : Type*} [CompleteLinearOrder β] (f : ι → Ω → β)
    (b : β) : (⨆ i, f i) ⁻¹' (Set.Ioi b) = ⋃ i, f i ⁻¹' (Set.Ioi b) := by sorry
