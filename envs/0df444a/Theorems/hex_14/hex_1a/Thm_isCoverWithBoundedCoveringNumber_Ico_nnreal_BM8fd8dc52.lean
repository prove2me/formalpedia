-- Prove2me | Theorems.hex_14.hex_1a.Thm_isCoverWithBoundedCoveringNumber_Ico_nnreal_BM8fd8dc52
-- name    : isCoverWithBoundedCoveringNumber_Ico_nnreal_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:30.603577+00:00
-- url     : https://prove2.me/theorems/141afd12-e62b-5414-87dc-4e6133ba8b19
-- title:
--   is Cover With Bounded Covering Number Ico nnreal
-- statement:
--   The source theorem `isCoverWithBoundedCoveringNumber_Ico_nnreal` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/HasBoundedInternalCoveringNumber.lean#L56-L123

import Definitions.hex_d0.hex_46.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covers by sets with bounded covering exponent

-/


open MeasureTheory Metric
open scoped ENNReal NNReal

variable {T : Type*} [PseudoEMetricSpace T] {A : Set T} {c : ℝ≥0∞} {ε : ℝ≥0} {d : ℝ}

open scoped Pointwise in
theorem isCoverWithBoundedCoveringNumber_Ico_nnreal_BM8fd8dc52 :
    IsCoverWithBoundedCoveringNumber (fun n ↦ Set.Ico (0 : ℝ≥0) (n + 1)) Set.univ
      (fun n ↦ 3 * (n + 1)) (fun _ ↦ 1) := by sorry
