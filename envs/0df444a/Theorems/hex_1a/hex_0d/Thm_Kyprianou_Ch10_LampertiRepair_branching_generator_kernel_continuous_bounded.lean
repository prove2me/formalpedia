-- Prove2me | Theorems.hex_1a.hex_0d.Thm_Kyprianou_Ch10_LampertiRepair_branching_generator_kernel_continuous_bounded
-- name    : Kyprianou.Ch10.LampertiRepair.branching_generator_kernel_continuous_bounded
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:52:29.654489+00:00
-- url     : https://prove2.me/theorems/1a0d2971-5bcc-54f7-ab92-e004ec6439ab
-- title:
--   The exponential branching generator is bounded and continuous at infinity
-- statement:
--   At finite mass this is ordinary exponential continuity; at infinite mass the decaying exponential dominates the linear factor.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.ContinuousMap.Compact

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.branching_generator_kernel_continuous_bounded
    (c q : ℝ) (hq : 0 < q) :
    Continuous (fun z : Mass => c * (z.toReal * Real.exp (-(q * z.toReal)))) ∧
    ∃ B : ℝ, ∀ z : Mass, ‖c * (z.toReal * Real.exp (-(q * z.toReal)))‖ ≤ B := by sorry
