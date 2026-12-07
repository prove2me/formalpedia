-- Prove2me | Theorems.hex_29.hex_9e.Thm_Kyprianou_Ch10_ProgenyClock_population_exit_clocks_are_ae_measurable
-- name    : Kyprianou.Ch10.ProgenyClock.population_exit_clocks_are_ae_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:22:10.684053+00:00
-- url     : https://prove2.me/theorems/299e20b0-b831-5c1f-b78c-767ff53fb77a
-- title:
--   Both actual population exit clocks are almost surely measurable
-- statement:
--   For strict upper crossings use right continuity; for zero contact use actual absorption, so rational observations approximate both clocks.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction upcross)
set_option autoImplicit false

theorem Kyprianou.Ch10.ProgenyClock.population_exit_clocks_are_ae_measurable {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hR : HasCadlagPaths Y) (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (x a : Time) :
    AEMeasurable (upcross Y a) (Y.law x) ∧ AEMeasurable (extinction Y) (Y.law x) := by
  sorry
