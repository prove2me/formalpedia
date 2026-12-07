-- Prove2me | Theorems.hex_1f.hex_d0.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_transport_below_physical_cap
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_transport_below_physical_cap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:47:29.630927+00:00
-- url     : https://prove2.me/theorems/1fd0cdf8-4731-578b-bec1-6248c23151b1
-- title:
--   Reciprocal transport before the original physical cap
-- statement:
--   Before the original killing or strict-negative cap, reciprocal time transports the actual driver exponential to the population compensator.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_transport_below_physical_cap {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hX : Measurable (fun t : Time => X.path t w)) (b q : Time)
    (hb : Clock.reciprocal X.path w b ≠ ⊤)
    (hk : (b : Mass) ≤ kill w) (hτ : (b : Mass) ≤ Levy.firstStrictNegative X.path w) :
    let A := Clock.reciprocal X.path w
    let L (r : ℝ) := if (Real.toNNReal r : Mass) < kill w
      then Real.exp (-((q : ℝ)*X.path (Real.toNNReal r) w)) else 0
    let G (z : Mass) := z.toReal * (expNegMass q z).toReal
    (∫ r in Ioc (0 : ℝ) (b : ℝ), L r) =
      ∫ s in Ioc (0 : ℝ) (A b).toReal, G (lampertiForward X kill w (Real.toNNReal s)) := by
  sorry
