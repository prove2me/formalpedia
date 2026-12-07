-- Prove2me | Theorems.hex_1e.hex_85.Thm_Kyprianou_Ch10_SupremumRepair_population_finite_barrier_from_progeny_exit
-- name    : Kyprianou.Ch10.SupremumRepair.population_finite_barrier_from_progeny_exit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:26:14.699691+00:00
-- url     : https://prove2.me/theorems/1e858698-aa40-56d4-885a-7c241ac91d48
-- title:
--   The zero-rate progeny exit identity gives the finite population supremum law
-- statement:
--   Convert strict exits to the complement of the rational barrier event. The discount is one on each finite exit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup upcross extinction)

open Kyprianou.Ch10.StageD (scaleZ extendedProgenyLaplace_zero_finite)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 discountedProgenyV3)

theorem Kyprianou.Ch10.SupremumRepair.population_finite_barrier_from_progeny_exit {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (x a : Time) (W : Time → ℝ)
    (hR : HasCadlagPaths Y) (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (hWa : 0 < W a)
    (hLaw : (∫⁻ w in {w | upcross Y a w < extinction Y w},
        discountedProgenyV3 Y 0 w (upcross Y a w) ∂Y.law x).toReal =
        scaleZ 0 W (a-x) - W (a-x) * scaleZ 0 W a / W a) :
    (Y.law x {w | populationSup Y w ≤ (a : Mass)}).toReal = W (a-x) / W a := by
  sorry
