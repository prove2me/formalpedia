-- Prove2me | solution 1 for ProbabilityTheory.edist_modification_holderModification_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:32:53.043239+00:00
-- url     : https://prove2.me/submissions/3d13c109-9079-46e0-bfaf-c6f0d0111eef

import Definitions.hex_f6.hex_1e.Def_SourceProof_ceef003ef78e7468e29c22f2_BM8fd8dc52
import Definitions.hex_1f.hex_9e.Def_BrownianMotion_Continuity_KolmogorovChentsov_F001_BM8fd8dc52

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

section HolderSet

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

theorem solution (hT : HasCoveringExponent U c d)
    [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p)
    (t : T) (htU : t ∈ U) :
    ∀ᵐ ω ∂P, edist (holderModification X β p U t ω) (X t ω) = 0 := by
  first
  | exact Prove2MeSourceProof.h_ceef003ef78e7468e29c22f2
  | apply Prove2MeSourceProof.h_ceef003ef78e7468e29c22f2 <;> assumption
