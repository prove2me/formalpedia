-- Prove2me | solution 1 for Dense.holderWith_extend_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:04:07.85798+00:00
-- url     : https://prove2.me/submissions/4067a68a-ba3e-4c94-8187-6713638cc93b

import Definitions.hex_be.hex_3c.Def_SourceProof_27cd69ca80d6c18aaca80d6a_BM8fd8dc52
import Mathlib.Topology.MetricSpace.HolderNorm



open Bornology Filter

open scoped NNReal ENNReal Topology

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [CompleteSpace Y]
    {C r : ℝ≥0} {s : Set X} {f : s → Y}

theorem solution (hs : Dense s) (hf : HolderWith C r f) (hr : 0 < r) :
    HolderWith C r (hs.extend f) := by
  first
  | exact Prove2MeSourceProof.h_27cd69ca80d6c18aaca80d6a
  | apply Prove2MeSourceProof.h_27cd69ca80d6c18aaca80d6a <;> assumption
