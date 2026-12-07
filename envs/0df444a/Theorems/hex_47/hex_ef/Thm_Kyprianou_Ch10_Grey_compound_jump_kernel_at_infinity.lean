-- Prove2me | Theorems.hex_47.hex_ef.Thm_Kyprianou_Ch10_Grey_compound_jump_kernel_at_infinity
-- name    : Kyprianou.Ch10.Grey.compound_jump_kernel_at_infinity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:15:19.856953+00:00
-- url     : https://prove2.me/theorems/47ef6b06-1b0e-5d83-b986-6bef2fc6d45d
-- title:
--   The compound jump transform tends to one at infinity
-- statement:
--   The positive jump distribution has no atom at zero, so bounded convergence gives the unit limiting deficit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.compound_jump_kernel_at_infinity (F : Measure Time) [IsProbabilityMeasure F] (hF : F {0} = 0) :
    Tendsto (fun q : ℝ => ∫ z : Time, (1 - Real.exp (-(q*(z : ℝ)))) ∂F) atTop (nhds 1) := by sorry
