-- Prove2me | solution 1 for SunflowerBehrendV2.planar_subdivision_semiperimeter_gain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:52:57.045835+00:00
-- url     : https://prove2.me/submissions/cecf1b6f-4db0-4cb7-b3bd-a3bfa28da3fd

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Basic
import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution (a b c e1 e2 : Nat)
    (hgain : c < e1 + e2) :
    a + b + c < a + b + (e1 + e2) ∧
    (a + b + (e1 + e2)) - (a + b + c) = (e1 + e2) - c := by
  constructor <;> omega
