-- Prove2me | solution 2 for RleRelaxationV3.int_mul_nn
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:56:57.577244+00:00
-- url     : https://prove2.me/submissions/7b2818b9-1649-44cf-8dfc-a6050d256444

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Int.mul_nonneg ha hb
