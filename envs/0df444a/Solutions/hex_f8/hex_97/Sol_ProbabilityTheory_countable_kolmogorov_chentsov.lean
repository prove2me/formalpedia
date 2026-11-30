-- Prove2me | solution 1 for ProbabilityTheory.countable_kolmogorov_chentsov
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:31:11.735605+00:00
-- url     : https://prove2.me/submissions/034f8b2c-1f8d-47ce-befb-c207e998d0ce

import Definitions.hex_0a.hex_ec.Def_SourceProof_8a8aca2c25ef7f6b9a2ad631
import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52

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

theorem solution (hT : HasCoveringExponent U c d)
    (hX : IsAEKolmogorovProcess X P p q M)
    (hd_pos : 0 < d) (hdq_lt : d < q) (hβ_pos : 0 < β)
    (T' : Set T) [hT' : Countable T'] (hT'U : T' ⊆ U) :
    ∫⁻ ω, ⨆ (s : T') (t : T'), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p) ∂P
      ≤ M * constL c d p q β := by
  first
  | exact Prove2MeSourceProof.h_8a8aca2c25ef7f6b9a2ad631
  | apply Prove2MeSourceProof.h_8a8aca2c25ef7f6b9a2ad631 <;> assumption
