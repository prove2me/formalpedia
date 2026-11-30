-- Prove2me | Theorems.hex_19.hex_ff.Thm_ProbabilityTheory_indistinguishable_of_edist_modification_on
-- name    : ProbabilityTheory.indistinguishable_of_edist_modification_on
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:35:03.819734+00:00
-- url     : https://prove2.me/theorems/19ff8434-f8e9-55bc-9bfe-64ec85d229a1
-- title:
--   Probability Theory: indistinguishable of edist modification on
-- statement:
--   The source theorem `ProbabilityTheory.indistinguishable_of_edist_modification_on` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L776-L793

import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52
import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.HolderNorm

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

open TopologicalSpace in
theorem ProbabilityTheory.indistinguishable_of_edist_modification_on {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [PseudoEMetricSpace E] [TopologicalSpace T]
    [SeparableSpace T] {P : Measure Ω} {U : Set T} (hU : IsOpen U)
    {X Y : T → Ω → E}
    (hX : ∀ᵐ ω ∂P, ContinuousOn (X · ω) U) (hY : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) U)
    (h : ∀ t ∈ U, ∀ᵐ ω ∂P, edist (X t ω) (Y t ω) = 0) :
    ∀ᵐ ω ∂P, ∀ t ∈ U, edist (X t ω) (Y t ω) = 0 := by sorry
