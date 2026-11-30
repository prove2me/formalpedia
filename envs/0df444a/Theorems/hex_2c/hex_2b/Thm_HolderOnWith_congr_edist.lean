-- Prove2me | Theorems.hex_2c.hex_2b.Thm_HolderOnWith_congr_edist
-- name    : HolderOnWith.congr_edist
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:19:12.962451+00:00
-- url     : https://prove2.me/theorems/2c2b7d11-a2d6-4403-9e9c-d96d90a37f6f
-- title:
--   Holder On With: congr edist
-- statement:
--   The source theorem `HolderOnWith.congr_edist` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L726-L733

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

theorem HolderOnWith.congr_edist {T E : Type*} [PseudoEMetricSpace T] [PseudoEMetricSpace E]
    {f g : T → E} {U : Set T} {C : ℝ≥0} {β : ℝ≥0}
    (hfg : ∀ s t, s ∈ U → t ∈ U → edist (g s) (g t) = edist (f s) (f t))
    (hf : HolderOnWith C β f U) :
    HolderOnWith C β g U := by sorry
