-- Prove2me | solution 1 for HolderWith.HolderWith_of_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:43:54.971635+00:00
-- url     : https://prove2.me/submissions/6e929250-04c7-430b-b6f2-f39fb34ec85e

import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

set_option autoImplicit false

theorem solution {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {C₁ C₂ r s t : ℝ≥0} (hf₁ : HolderWith C₁ r f) (hf₂ : HolderWith C₂ t f)
    (hrs : r ≤ s) (hst : s ≤ t) : HolderWith (max C₁ C₂) s f := by
  exact HolderWith.of_le_of_le hf₁ hf₂ hrs hst

