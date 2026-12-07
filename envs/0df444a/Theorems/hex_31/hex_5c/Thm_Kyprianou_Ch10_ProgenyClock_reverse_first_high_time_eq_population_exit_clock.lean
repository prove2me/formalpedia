-- Prove2me | Theorems.hex_31.hex_5c.Thm_Kyprianou_Ch10_ProgenyClock_reverse_first_high_time_eq_population_exit_clock
-- name    : Kyprianou.Ch10.ProgenyClock.reverse_first_high_time_eq_population_exit_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:50:12.196492+00:00
-- url     : https://prove2.me/theorems/315c7570-a564-5654-918b-2ffe528edc11
-- title:
--   The reverse upper crossing clock agrees with stopped progeny under finite observations
-- statement:
--   Recover each finite high population coordinate and use continuity of the clock at the first upcrossing. The inverse clock gives the opposite inequality.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)

theorem Kyprianou.Ch10.ProgenyClock.reverse_first_high_time_eq_population_exit_clock {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a τ : Time)
    (hStart : Y.process 0 w ≤ (a : Mass))
    (hτ : upcross Y a w = (τ : Mass))
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hRight : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hClockRight : ContinuousWithinAt (Clock.occupation Y.process w) (Ici τ) τ)
    (hApproach : sInf ((fun t : Time => (t : Mass)) '' {t : Time |
      (a : Mass) < Y.process t w ∧ Y.process t w < ⊤ ∧ Clock.occupation Y.process w t < ⊤}) =
      (τ : Mass)) :
    sInf ((fun u : Time => (u : Mass)) '' {u : Time |
      ∃ v : ℝ, lampertiReverse Y w u = some v ∧ (a : ℝ) < v}) =
      stoppedProgenyV3 Y w (upcross Y a w) := by
  sorry
