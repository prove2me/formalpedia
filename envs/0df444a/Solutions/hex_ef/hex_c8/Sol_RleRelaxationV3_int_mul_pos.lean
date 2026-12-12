-- Prove2me | solution 1 for RleRelaxationV3.int_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:54:22.813291+00:00
-- url     : https://prove2.me/submissions/cd3812c0-e951-403c-84cf-f69890f90441

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Int.mul_pos ha hb
