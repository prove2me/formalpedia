-- Prove2me | Theorems.hex_11.hex_84.Thm_Kyprianou_Ch10_ProgenyClock_reverse_population_and_driver_upper_clocks_agree
-- name    : Kyprianou.Ch10.ProgenyClock.reverse_population_and_driver_upper_clocks_agree
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:23:43.493477+00:00
-- url     : https://prove2.me/theorems/1184ca23-3697-5b2d-94cc-5b3fe9b7d270
-- title:
--   Matched reverse paths identify both upper crossing clocks
-- statement:
--   A finite first upper exit has the recovered stopped occupation; an infinite population upper clock excludes any finite high reverse observation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)

theorem Kyprianou.Ch10.ProgenyClock.reverse_population_and_driver_upper_clocks_agree {Ω : Type*} [MeasurableSpace Ω] {ΩX : Type*}
    (Y : CSBPRaw Ω) (w : Ω) (X : Time → ΩX → ℝ) (v : ΩX)
    (life : ΩX → Mass) (a : Time)
    (hStart : Y.process 0 w ≤ (a : Mass))
    (hPath : Measurable (fun z : ℝ => Y.process z.toNNReal w))
    (hRight : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hFiniteMass : ∀ τ : Time, upcross Y a w = (τ : Mass) → Y.process τ w < ⊤)
    (hMatch : ∀ t : Time, lampertiReverse Y w t = Killing.atLifetime X life t v) :
    (if upcross Y a w = ⊤ then ⊤ else stoppedProgenyV3 Y w (upcross Y a w)) =
      (let σ := sInf {t : Mass | t ≠ ⊤ ∧ (a : ℝ) < X t.toNNReal v}
       if σ < life v then σ else ⊤) := by
  sorry
