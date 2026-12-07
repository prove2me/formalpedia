-- Prove2me | Theorems.hex_19.hex_54.Thm_Kyprianou_Ch10_Grey_population_future_survival_from_past
-- name    : Kyprianou.Ch10.Grey.population_future_survival_from_past
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T14:15:17.147476+00:00
-- url     : https://prove2.me/theorems/1954951d-b29a-53eb-a5d7-f4cf6f796b3c
-- title:
--   The original Markov law expresses survival beyond a future horizon
-- statement:
--   Use the common entrance cumulant in the zero-event transition kernel and take its complement. The resulting integral is valid on every event in the original natural history.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.population_future_survival_from_past {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hY : HasIdentifiedMechanism Y T)
    (x s t : Time) (A : Set Ω) (hA : MeasurableSet[naturalPast Y s] A)
    (hp : 0 < Y.law 1 {w | Y.process t w = 0}) :
    let v := Real.toNNReal (-Real.log (Y.law 1 {w | Y.process t w = 0}).toReal)
    Y.law x (A ∩ {w | Y.process (s+t) w ≠ 0}) =
      ∫⁻ w in A, 1 - expNegMass v (Y.process s w) ∂Y.law x := by sorry
