-- Prove2me | Theorems.hex_10.hex_3a.Thm_IsCoverWithBoundedCoveringNumber_HasBoundedCoveringNumber_univ
-- name    : IsCoverWithBoundedCoveringNumber.HasBoundedCoveringNumber_univ
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:25:54.290174+00:00
-- url     : https://prove2.me/theorems/103ad707-dd48-4fb9-b17e-05433e109b27
-- title:
--   Is Cover With Bounded Covering Number: Has Bounded Covering Number univ
-- statement:
--   The source theorem `IsCoverWithBoundedCoveringNumber.HasBoundedCoveringNumber_univ` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L215-L249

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

theorem IsCoverWithBoundedCoveringNumber.HasBoundedCoveringNumber_univ
    {C : ℕ → Set T} {c : ℕ → ℝ≥0∞}
    (hC : IsCoverWithBoundedCoveringNumber C (Set.univ : Set T) c (fun _ ↦ d)) (n : ℕ) :
    HasCoveringExponent (Set.univ : Set (C n)) (c n) d := by sorry
