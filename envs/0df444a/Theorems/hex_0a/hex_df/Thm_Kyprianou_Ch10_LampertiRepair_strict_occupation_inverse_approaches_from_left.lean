-- Prove2me | Theorems.hex_0a.hex_df.Thm_Kyprianou_Ch10_LampertiRepair_strict_occupation_inverse_approaches_from_left
-- name    : Kyprianou.Ch10.LampertiRepair.strict_occupation_inverse_approaches_from_left
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T11:39:17.879666+00:00
-- url     : https://prove2.me/theorems/0adfd6ca-2dd8-5ed7-82f6-9779cc76e3ee
-- title:
--   The genuine occupation inverse approaches a strictly increasing finite level from the left
-- statement:
--   Earlier occupation levels give strict lower bounds on the physical inverse, and left continuity of the clock gives strictly earlier crossing witnesses.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.strict_occupation_inverse_approaches_from_left (A : Time → Mass) (a s : Time)
    (ha : 0 < a) (hMono : Monotone A)
    (hBelow : ∀ t < a, A t < (s : Mass))
    (hLeft : Tendsto A (𝓝[<] a) (𝓝 (s : Mass))) :
    (∀ v < s, Clock.inverse A (v : Mass) < (a : Mass)) ∧
      Tendsto (fun v : Time => (Clock.inverse A (v : Mass)).toNNReal)
        (𝓝[<] s) (𝓝[<] a) := by sorry
