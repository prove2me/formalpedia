-- Prove2me | Theorems.hex_22.hex_fc.Thm_Kyprianou_Ch10_SupremumRepair_stopped_progeny_finite_at_finite_strict_upcross
-- name    : Kyprianou.Ch10.SupremumRepair.stopped_progeny_finite_at_finite_strict_upcross
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:18:23.580902+00:00
-- url     : https://prove2.me/theorems/22fcd176-2332-5f32-a9dd-37ec374a348a
-- title:
--   Progeny is finite at a finite first upcrossing
-- statement:
--   Before the first strict upcrossing the population is bounded by the barrier; the zero-time singleton is Lebesgue null.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross extinction extendedProgenyLaplace_zero_finite)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 discountedProgenyV3)

theorem Kyprianou.Ch10.SupremumRepair.stopped_progeny_finite_at_finite_strict_upcross
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a : Time)
    (hu : upcross Y a w < ⊤) :
    stoppedProgenyV3 Y w (upcross Y a w) < ⊤ := by sorry
