-- Prove2me | Theorems.hex_46.hex_0a.Thm_Kyprianou_Ch10_ProgenyClock_actual_reverse_lifetime_equals_total_progeny_without_abrupt_crossings
-- name    : Kyprianou.Ch10.ProgenyClock.actual_reverse_lifetime_equals_total_progeny_without_abrupt_crossings
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:52:41.185657+00:00
-- url     : https://prove2.me/theorems/460a13b1-0126-5e02-a39c-cb606eb95533
-- title:
--   The actual reverse lifetime equals total progeny without abrupt upper crossings
-- statement:
--   At finite driver lifetime, compact boundedness and upper-clock transport exclude all infinite population states. At infinite driver lifetime the occupation inverse must be finite at every finite level.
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

theorem Kyprianou.Ch10.ProgenyClock.actual_reverse_lifetime_equals_total_progeny_without_abrupt_crossings {Ω D : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (w : Ω) (X : Time → D → ℝ) (d : D)
    (life : D → Mass) (x : Time)
    (hStart : Y.process 0 w = (x : Mass))
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hRight : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hFinite : ∀ a : ℕ, x ≤ (a : Time) → ∀ τ : Time,
      upcross Y (a : Time) w = (τ : Mass) → Y.process τ w < ⊤)
    (hDriverBound : ∀ b : Time, ∃ M : ℝ, ∀ t ≤ b, X t d ≤ M)
    (hMatch : ∀ t : Time, lampertiReverse Y w t = Killing.atLifetime X life t d) :
    life d = Progeny.total Y.process w := by
  sorry
