-- Prove2me | Theorems.hex_02.hex_af.Thm_Metric_HasCoveringExponent_ediam_le
-- name    : Metric.HasCoveringExponent.ediam_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:09:07.016954+00:00
-- url     : https://prove2.me/theorems/02afe74b-cda0-5577-9c97-0fc1845f0de9
-- title:
--   Metric Has Covering Exponent: ediam le
-- statement:
--   The source theorem `Metric.HasCoveringExponent.ediam_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/HasBoundedInternalCoveringNumber.lean#L23-L44

import Definitions.hex_7c.hex_47.Def_BrownianMotion_Continuity_CoveringNumber_F000_BM8fd8dc52
import Definitions.hex_d0.hex_27.Def_BrownianMotion_P2MCompat_Mathlib_Topology_MetricSpace_CoveringExponent_F000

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

theorem Metric.HasCoveringExponent.ediam_le
    (h : HasCoveringExponent A c d) (hd : 0 < d) :
    Metric.ediam A ≤ c ^ d⁻¹ := by sorry
