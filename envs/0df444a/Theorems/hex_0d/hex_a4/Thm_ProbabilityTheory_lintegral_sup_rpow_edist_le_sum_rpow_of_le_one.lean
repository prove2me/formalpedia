-- Prove2me | Theorems.hex_0d.hex_a4.Thm_ProbabilityTheory_lintegral_sup_rpow_edist_le_sum_rpow_of_le_one
-- name    : ProbabilityTheory.lintegral_sup_rpow_edist_le_sum_rpow_of_le_one
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:49:35.385856+00:00
-- url     : https://prove2.me/theorems/0da41ace-6a11-4347-b7e2-d4737a6102a2
-- title:
--   Probability Theory: lintegral sup rpow edist le sum rpow of le one
-- statement:
--   The source theorem `ProbabilityTheory.lintegral_sup_rpow_edist_le_sum_rpow_of_le_one` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L420-L433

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

section Aux

end Aux

open ProbabilityTheory

variable {T Ω E : Type*} [PseudoEMetricSpace T] {mΩ : MeasurableSpace Ω}
  [PseudoEMetricSpace E]
  {p q : ℝ} {M : ℝ≥0} {P : Measure Ω} {X : T → Ω → E}

section Measurability

variable [MeasurableSpace E] [BorelSpace E]

end Measurability

section FirstTerm

variable {J : Set T}

end FirstTerm



variable {J : Set T} {C : ℕ → Finset T} {ε : ℕ → ℝ≥0} {j k m : ℕ}

theorem ProbabilityTheory.lintegral_sup_rpow_edist_le_sum_rpow_of_le_one (hp : p ≤ 1)
    (hX : IsAEKolmogorovProcess X P p q M) (hm : m ≤ k) :
    ∫⁻ ω, ⨆ (t : C k), edist (X t ω) (X (chainingSeq C t k m) ω) ^ p ∂P
      ≤ ∑ i ∈ Finset.range (k - m), ∫⁻ ω, ⨆ (t : C k),
        edist (X (chainingSeq C t k (m + i)) ω)
          (X (chainingSeq C t k (m + i + 1)) ω) ^ p ∂P := by sorry
