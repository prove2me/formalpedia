-- Prove2me | solution 2 for SunflowerBehrendV2.planar_subdivision_semiperimeter_gain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:21:16.17331+00:00
-- url     : https://prove2.me/submissions/750a47ad-6656-4468-b65b-c977475b9f2d

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution (a b c e1 e2 : Nat)
    (hgain : c < e1 + e2) :
    a + b + c < a + b + (e1 + e2) ∧
    (a + b + (e1 + e2)) - (a + b + c) = (e1 + e2) - c := by
  omega
