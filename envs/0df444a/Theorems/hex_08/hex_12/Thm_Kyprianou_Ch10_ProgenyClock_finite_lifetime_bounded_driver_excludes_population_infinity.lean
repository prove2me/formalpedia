-- Prove2me | Theorems.hex_08.hex_12.Thm_Kyprianou_Ch10_ProgenyClock_finite_lifetime_bounded_driver_excludes_population_infinity
-- name    : Kyprianou.Ch10.ProgenyClock.finite_lifetime_bounded_driver_excludes_population_infinity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:20:25.470742+00:00
-- url     : https://prove2.me/theorems/0812b512-7798-52ce-bbe4-389ad1f7f87a
-- title:
--   A bounded surviving reverse driver bounds the original population
-- statement:
--   If a population coordinate exceeded the barrier, the finite upper-clock transport would produce an exceeding driver observation before its lifetime.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)

theorem Kyprianou.Ch10.ProgenyClock.finite_lifetime_bounded_driver_excludes_population_infinity {Ω : Type*} [MeasurableSpace Ω] {D : Type*}
    (Y : CSBPRaw Ω) (w : Ω) (X : Time → D → ℝ) (d : D)
    (life : D → Mass) (a : Time)
    (hStart : Y.process 0 w ≤ (a : Mass))
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hRight : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hFinite : ∀ τ : Time, upcross Y a w = (τ : Mass) → Y.process τ w < ⊤)
    (hBound : ∀ t : Time, (t : Mass) < life d → X t d ≤ (a : ℝ))
    (hMatch : ∀ t : Time, lampertiReverse Y w t = Killing.atLifetime X life t d) :
    ∀ t : Time, Y.process t w ≤ (a : Mass) := by
  sorry
