-- Prove2me | solution 1 for MemHolder.mono
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:19:24.302621+00:00
-- url     : https://prove2.me/submissions/b10ca32f-04a8-4158-9f76-ef8c47594c2b

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

set_option autoImplicit false

theorem solution {X Y : Type*} [PseudoMetricSpace X] [hX : BoundedSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {r s : ℝ≥0} (hf : MemHolder r f) (hs : s ≤ r) :
    MemHolder s f := by
  exact MemHolder.of_le hf hs

