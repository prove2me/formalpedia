-- Prove2me | solution 1 for RleRelaxationV3.int_mul_nn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:54:23.607331+00:00
-- url     : https://prove2.me/submissions/e6b1cafd-426b-4aee-bb34-b586b6f594f5

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Int.mul_nonneg ha hb
