-- Prove2me | Theorems.hex_0d.hex_e6.Thm_Kyprianou_Ch10_LampertiRepair_occupation_clock_remains_in_budget_at_or_before_inverse
-- name    : Kyprianou.Ch10.LampertiRepair.occupation_clock_remains_in_budget_at_or_before_inverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:16:19.793127+00:00
-- url     : https://prove2.me/theorems/0de659fb-2619-5274-8e7b-a092c14e26b0
-- title:
--   The actual occupation clock has not exceeded its budget at or before its strict inverse
-- statement:
--   Any strict excess at a finite physical time would already have occurred earlier, contradicting the infimum defining the original inverse.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.occupation_clock_remains_in_budget_at_or_before_inverse
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (K : Mass) (t : Time)
    (ht : (t : Mass) ≤ Clock.inverse (Clock.occupation Y w) K) :
    Clock.occupation Y w t ≤ K := by sorry
