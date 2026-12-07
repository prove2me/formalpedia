-- Prove2me | Theorems.hex_47.hex_23.Thm_Kyprianou_Ch10_Bridges_forward_prefix_agreement_on_alive_clock
-- name    : Kyprianou.Ch10.Bridges.forward_prefix_agreement_on_alive_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:42:46.150248+00:00
-- url     : https://prove2.me/theorems/472390f1-da04-5cfc-ae9d-9ace13bb3f74
-- title:
--   The raw Lamperti prefix agrees with the forward process before killing
-- statement:
--   Monotonicity of the inverse clocks puts every earlier observation before the same finite killing threshold.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.forward_prefix_agreement_on_alive_clock
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (t : Time)
    (hFin : Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≠ ⊤)
    (hLive : Clock.inverse (Clock.reciprocal X.path w) (t : Mass) < Levy.firstStrictNegative X.path w) :
    (fun s : {s : Time // s ≤ t} =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w)
        (s.1 : Mass)).toNNReal w)) =
    (fun s : {s : Time // s ≤ t} => lampertiForward X (fun _ => ⊤) w s.1) := by sorry
