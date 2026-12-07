-- Prove2me | Theorems.hex_1d.hex_bb.Thm_Kyprianou_Ch10_LampertiRepair_countable_population_low_then_high_bound
-- name    : Kyprianou.Ch10.LampertiRepair.countable_population_low_then_high_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:57:55.167873+00:00
-- url     : https://prove2.me/theorems/1dbb574e-7cb0-5134-93fe-571e52bf9569
-- title:
--   The low-then-high bound holds on a countable observation family
-- statement:
--   Sort the finite initial observations into chronological order and apply the finite bound. Continuity from below preserves the same bound on the countable event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.countable_population_low_then_high_bound
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ)
    (hLap : ∀ (x t q : Time), laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass))
    (x U a e : Time) (τ : ℕ → Time)
    (hU : ∀ i, τ i ≤ U)
    (hBounds : ∀ i, (1/2 : Time) ≤ (u ((U-τ i : Time) : ℝ) 1).toNNReal ∧
      (u ((U-τ i : Time) : ℝ) 1).toNNReal ≤ 2) :
    ENNReal.ofReal (1-Real.exp (-((a : ℝ)/2))) *
      Y.law x {w | ∃ i j : ℕ, τ j < τ i ∧
        Y.process (τ j) w ≤ (e : Mass) ∧ (a : Mass) ≤ Y.process (τ i) w}
      ≤ ENNReal.ofReal (2*(e : ℝ)) := by sorry
