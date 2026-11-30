-- Prove2me | Theorems.hex_1e.hex_fe.Thm_Metric_measure_le_of_isCover
-- name    : Metric.measure_le_of_isCover
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:10:59.834722+00:00
-- url     : https://prove2.me/theorems/1efe6806-78b1-48a8-9064-a4d0fc32bfc0
-- title:
--   Metric: measure le of is Cover
-- statement:
--   The source theorem `Metric.measure_le_of_isCover` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/CoveringNumber.lean#L134-L148

import Definitions.hex_96.hex_26.Def_BrownianMotion_Auxiliary_MeasureTheory_F000_BM8fd8dc52
import Definitions.hex_25.hex_9d.Def_BrownianMotion_Auxiliary_MeasureTheory_F001_BM8fd8dc52
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covering and packing numbers

### References
- Vershynin, High-Dimensional Probability (section 4.2)
-/


open EMetric Set Metric
open scoped ENNReal NNReal

section PseudoEMetricSpace

variable {E : Type*} [PseudoEMetricSpace E] {r ε ε' : ℝ≥0} {A B C : Set E}

end PseudoEMetricSpace



open MeasureTheory Measure

open Metric



open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {ε : ℝ≥0} {A C : Set E}

theorem Metric.measure_le_of_isCover (hC : IsCover ε A C) (hε : ε ≠ 0) :
    μ A ≤ C.encard * μ (closedEBall (0 : E) ε) := by sorry
