-- Prove2me | Theorems.hex_2a.hex_6a.Thm_Kyprianou_Ch10_Grey_cumulant_continuous_at_zero_parameter
-- name    : Kyprianou.Ch10.Grey.cumulant_continuous_at_zero_parameter
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T09:47:58.623073+00:00
-- url     : https://prove2.me/theorems/2a6aeb36-fe40-5147-b8f5-23fe07758889
-- title:
--   The population cumulant is continuous at zero Laplace parameter
-- statement:
--   The bounded Laplace kernel is continuous in the parameter even at infinite mass, where the kernel vanishes identically. Dominated convergence and the inverse logarithm give continuity of the actual cumulant.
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

theorem Kyprianou.Ch10.Grey.cumulant_continuous_at_zero_parameter {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hl : ∀ (x t θ : Time), laplace Y x t θ =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (t : Time) :
    Tendsto (u (t : ℝ)) (nhds (0 : Time)) (nhds (u (t : ℝ) 0)) := by sorry
