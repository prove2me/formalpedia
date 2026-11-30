-- Prove2me | solution 1 for Finset.iSup_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:04:18.853448+00:00
-- url     : https://prove2.me/submissions/da608e67-3a11-427a-ae85-2827b4d750a8

import Definitions.hex_2e.hex_e7.Def_SourceProof_a6022e15f8f45467f6ce2fb0
import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52
import Definitions.hex_d0.hex_46.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Order.CompleteLattice.Group
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Topology.EMetricSpace.PairReduction

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Stochastic processes satisfying the Kolmogorov condition

-/


open MeasureTheory Metric
open scoped ENNReal NNReal Finset

theorem solution {α ι : Type*} {β : Sort*} [CompleteLattice α] [AddCommMonoid α]
    [IsOrderedAddMonoid α] {I : Finset ι} (f : ι → β → α) :
    ⨆ (b), ∑ i ∈ I, f i b ≤ ∑ i ∈ I, ⨆ (b), f i b := by
  first
  | exact Prove2MeSourceProof.h_a6022e15f8f45467f6ce2fb0
  | apply Prove2MeSourceProof.h_a6022e15f8f45467f6ce2fb0 <;> assumption
