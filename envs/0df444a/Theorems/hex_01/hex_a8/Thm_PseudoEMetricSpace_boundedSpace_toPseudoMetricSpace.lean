-- Prove2me | Theorems.hex_01.hex_a8.Thm_PseudoEMetricSpace_boundedSpace_toPseudoMetricSpace
-- name    : PseudoEMetricSpace.boundedSpace_toPseudoMetricSpace
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:12:47.896794+00:00
-- url     : https://prove2.me/theorems/01a86b80-4dfb-4f06-8f19-ddd86f1aff38
-- title:
--   Pseudo EMetric Space: bounded Space to Pseudo Metric Space
-- statement:
--   The source theorem `PseudoEMetricSpace.boundedSpace_toPseudoMetricSpace` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L41-L51

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem PseudoEMetricSpace.boundedSpace_toPseudoMetricSpace {C : ℝ≥0}
    (hX : ∀ x y : X, edist x y ≤ C) :
    letI := PseudoEMetricSpace.toPseudoMetricSpace
      fun x y ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hX x y)
    BoundedSpace X := by sorry
