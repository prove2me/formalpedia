-- Prove2me | Theorems.hex_1e.hex_8b.Thm_Kyprianou_Ch10_Grey_branching_cumulant_parameter_continuity
-- name    : Kyprianou.Ch10.Grey.branching_cumulant_parameter_continuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:35:57.034853+00:00
-- url     : https://prove2.me/theorems/1e8b0458-86e6-57ae-beb1-3f263191259f
-- title:
--   The branching cumulant is continuous and increasing in the Laplace parameter
-- statement:
--   Bound the kernels by one and apply dominated convergence. Negative logarithm transfers the opposite monotonicity of the Laplace transform.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.branching_cumulant_parameter_continuity {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (u : Time → Time → Time) (hu : HasCumulant Y u) (t : Time) :
    Continuous (u t) ∧ Monotone (u t) := by sorry
