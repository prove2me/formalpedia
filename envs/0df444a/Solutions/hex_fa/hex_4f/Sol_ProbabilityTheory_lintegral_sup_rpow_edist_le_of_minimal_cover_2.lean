-- Prove2me | solution 2 for ProbabilityTheory.lintegral_sup_rpow_edist_le_of_minimal_cover
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:46:47.936285+00:00
-- url     : https://prove2.me/submissions/146114b8-5bf4-421c-8202-ca34d1afcddd

import Definitions.hex_6a.hex_28.Def_SourceProof_604aa7d20f94503a2240f0be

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

theorem solution (hp : 1 ≤ p)
    (hX : IsAEKolmogorovProcess X P p q M)
    (hε : ∀ n, ε n ≤ Metric.ediam J)
    (hC : ∀ n, IsCover (ε n) J (C n)) (hC_subset : ∀ n, (C n : Set T) ⊆ J)
    (hC_card : ∀ n, #(C n) = coveringNumber (ε n) J)
    {c₁ : ℝ≥0∞} {d : ℝ} (h_cov : HasCoveringExponent J c₁ d)
    (hm : m ≤ k) :
    ∫⁻ ω, ⨆ (t : C k), edist (X t ω) (X (chainingSeq C t k m) ω) ^ p ∂P
      ≤ M * c₁
        * (∑ j ∈ Finset.range (k - m),
          ε (m + j + 1) ^ (- d / p) * (ε (m + j) : ℝ≥0∞) ^ (q / p)) ^ p := by
  first
  | exact Prove2MeSourceProof.h_604aa7d20f94503a2240f0be
  | apply Prove2MeSourceProof.h_604aa7d20f94503a2240f0be <;> assumption

