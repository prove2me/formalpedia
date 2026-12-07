-- Prove2me | Theorems.hex_23.hex_1f.Thm_Kyprianou_Ch10_ProgenyClock_first_upper_crossing_has_finite_mass_ae_from_no_bounded_explosion
-- name    : Kyprianou.Ch10.ProgenyClock.first_upper_crossing_has_finite_mass_ae_from_no_bounded_explosion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:32:13.994889+00:00
-- url     : https://prove2.me/theorems/231fd17f-2290-5332-a2d8-8095eecae274
-- title:
--   An excluded abrupt bounded explosion gives finite mass at first upper crossing
-- statement:
--   Before the first upper crossing the population is bounded by the barrier; from an infinite crossing state, absorption would force an abrupt bounded explosion.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.first_upper_crossing_has_finite_mass_ae_from_no_bounded_explosion
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x a : Time) (hxa : x ≤ a)
    (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (hNull : Y.law x {w | ∃ τ : Time, 0 < τ ∧
      (∀ s < τ, Y.process s w ≤ (a : Mass)) ∧
      (∀ s ≥ τ, Y.process s w = ⊤)} = 0) :
    ∀ᵐ w ∂Y.law x, ∀ τ : Time, upcross Y a w = (τ : Mass) →
      Y.process τ w < ⊤ := by sorry
