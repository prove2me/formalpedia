-- Prove2me | solution 1 for Airr_86VV0F.OV97.c1_mult_combination_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:38:01.178598+00:00
-- url     : https://prove2.me/submissions/bc68b8d2-b2c8-4b25-9cc9-52b83a1ff799

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (m21 m3 tYD tD : Int)
    (hm21 : 0 ≤ m21) (hm3 : 0 ≤ m3) (hYD : 0 ≤ tYD) (hD : 0 ≤ tD) :
    0 ≤ m21 * tYD + 2 * m3 * tD :=
  Int.add_nonneg (Int.mul_nonneg hm21 hYD) (Int.mul_nonneg (Int.mul_nonneg (by decide) hm3) hD)
