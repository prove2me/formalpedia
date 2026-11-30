-- Prove2me | Theorems.hex_44.hex_a7.Thm_HolderOnWith_holderOnWith_of_le_of_le
-- name    : HolderOnWith.holderOnWith_of_le_of_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:19:01.81933+00:00
-- url     : https://prove2.me/theorems/44a754d8-cdf8-5224-bd64-61f5d2101d14
-- title:
--   Holder On With: holder On With of le of le
-- statement:
--   The source theorem `HolderOnWith.holderOnWith_of_le_of_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Topology.lean#L115-L120

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem HolderOnWith.holderOnWith_of_le_of_le {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {C₁ C₂ r s t : ℝ≥0} {u : Set X}
    (hf₁ : HolderOnWith C₁ r f u) (hf₂ : HolderOnWith C₂ t f u)
    (hrs : r ≤ s) (hst : s ≤ t) : HolderOnWith (max C₁ C₂) s f u := by sorry
