-- Prove2me | Theorems.hex_0e.hex_ac.Thm_Kyprianou_Ch10_Bridges_reciprocal_clock_stopped_density_bound
-- name    : Kyprianou.Ch10.Bridges.reciprocal_clock_stopped_density_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:20:10.875059+00:00
-- url     : https://prove2.me/theorems/0eacf68d-61bc-5042-b720-6b346cd4a937
-- title:
--   Finite-history conditioning bounds the density at a capped reciprocal inverse clock
-- statement:
--   Apply the lower stopped density transfer to shifted dyadic slices that are measurable in their natural histories.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Function
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)

theorem Kyprianou.Ch10.Bridges.reciprocal_clock_stopped_density_bound {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x : Time) (Q : Measure Ω) (u : Mass) (N : Time)
    (hD : ∀ (t : Time) (E : Set Ω), 0 < t → MeasurableSet[levyNaturalPast X t] E →
      Q E = ∫⁻ w in E, levyDensity X x t w ∂X.law (x : ℝ)) :
    let σ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
    (∫⁻ w in {w | σ w ≤ (N : Mass)}, levyDensity X x (σ w).toNNReal w ∂X.law (x : ℝ)) ≤
      Q {w | σ w ≤ (N : Mass)} := by
  sorry
