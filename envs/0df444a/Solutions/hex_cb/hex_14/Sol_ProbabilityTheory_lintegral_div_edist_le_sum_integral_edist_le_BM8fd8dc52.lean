-- Prove2me | solution 1 for ProbabilityTheory.lintegral_div_edist_le_sum_integral_edist_le_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:40:49.242585+00:00
-- url     : https://prove2.me/submissions/08b9c04b-e04e-4d27-919d-1f071886a0dc

import Definitions.hex_cc.hex_b8.Def_SourceProof_adcacbe25f775ede4346d632_BM8fd8dc52
import Definitions.hex_a7.hex_db.Def_BrownianMotion_Continuity_IsKolmogorovProcess_F000_BM8fd8dc52
import Mathlib.Data.Set.FiniteExhaustion

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}



variable [PseudoEMetricSpace T] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem solution (hT : Metric.ediam U < ∞)
    (hX : IsAEKolmogorovProcess X P p q M)
    (hβ : 0 < β) {J : Set T} [Countable J] (hJU : J ⊆ U) :
    ∫⁻ ω, ⨆ (s : J) (t : J), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p) ∂P
      ≤ ∑' (k : ℕ), 2 ^ (k * β * p)
          * ∫⁻ ω, ⨆ (s : J)
              (t : {t : J // edist s t ≤ 2 * 2⁻¹ ^ k * (Metric.ediam U + 1)}),
                edist (X s ω) (X t ω) ^p ∂P := by
  first
  | exact Prove2MeSourceProof.h_adcacbe25f775ede4346d632
  | apply Prove2MeSourceProof.h_adcacbe25f775ede4346d632 <;> assumption
