-- Prove2me | solution 2 for ProbabilityTheory.lintegral_sup_rpow_edist_cover_rescale
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:46:48.908475+00:00
-- url     : https://prove2.me/submissions/737e319f-b6da-4867-b3c4-d35534b41b93

import Definitions.hex_54.hex_62.Def_SourceProof_674352e47b5d14d467c35386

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



variable {J : Set T}

theorem solution (hX : IsAEKolmogorovProcess X P p q M) (hJ : J.Finite)
    {C : ℕ → Finset T} {ε₀ : ℝ≥0}
    (hC : ∀ i, IsCover (ε₀ * 2⁻¹ ^ i) J (C i)) (hC_subset : ∀ i, (C i : Set T) ⊆ J)
    (hC_card : ∀ i, #(C i) = coveringNumber (ε₀ * 2⁻¹ ^ i) J)
    {δ : ℝ≥0} (hδ_pos : 0 < δ) (hδ_le : δ ≤ ε₀ * 4)
    {k m : ℕ} (hm₁ : ε₀ * 2⁻¹ ^ m ≤ δ) (hm₂ : δ ≤ ε₀ * 4 * 2⁻¹ ^ m) (hmk : m ≤ k) :
    ∫⁻ ω, ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }),
        edist (X (chainingSeq C s k m) ω) (X (chainingSeq C t k m) ω) ^ p ∂P
      ≤ 2 ^ (p + 1) * M
        * (16 * δ * Nat.log2 (coveringNumber (δ/4) J).toNat) ^ q
        * coveringNumber (δ/4) J := by
  first
  | exact Prove2MeSourceProof.h_674352e47b5d14d467c35386
  | apply Prove2MeSourceProof.h_674352e47b5d14d467c35386 <;> assumption

