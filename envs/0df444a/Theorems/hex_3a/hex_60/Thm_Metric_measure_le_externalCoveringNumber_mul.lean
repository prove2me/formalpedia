-- Prove2me | Theorems.hex_3a.hex_60.Thm_Metric_measure_le_externalCoveringNumber_mul
-- name    : Metric.measure_le_externalCoveringNumber_mul
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:11:02.298232+00:00
-- url     : https://prove2.me/theorems/3a60e6fc-eae4-532c-bc7c-84bada492619
-- title:
--   Metric: measure le external Covering Number mul
-- statement:
--   The source theorem `Metric.measure_le_externalCoveringNumber_mul` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/CoveringNumber.lean#L150-L160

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

theorem Metric.measure_le_externalCoveringNumber_mul (A : Set E) (hε : ε ≠ 0) :
    μ A ≤ externalCoveringNumber ε A * μ (closedEBall (0 : E) ε) := by sorry
