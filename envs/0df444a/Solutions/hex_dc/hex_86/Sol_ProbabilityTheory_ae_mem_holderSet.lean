-- Prove2me | solution 1 for ProbabilityTheory.ae_mem_holderSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:30:44.417622+00:00
-- url     : https://prove2.me/submissions/73668b47-9b20-42fb-9269-230d59b4f8f4

import Definitions.hex_0c.hex_45.Def_SourceProof_e55e9c80b4d0fd8aa4de7691
import Definitions.hex_10.hex_4d.Def_BrownianMotion_Continuity_KolmogorovChentsov_F000_BM8fd8dc52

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



variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

theorem solution [MeasurableSpace E] [BorelSpace E]
    (hT : HasCoveringExponent U c d) (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p)
    {T' : Set T} (hT'_countable : T'.Countable) :
    ∀ᵐ ω ∂P, ω ∈ holderSet X T' p β U := by
  first
  | exact Prove2MeSourceProof.h_e55e9c80b4d0fd8aa4de7691
  | apply Prove2MeSourceProof.h_e55e9c80b4d0fd8aa4de7691 <;> assumption
