-- Prove2me | solution 2 for RleRelaxationV3.int_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:57:14.030708+00:00
-- url     : https://prove2.me/submissions/5781c230-400e-4838-9666-6d6d7924583a

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Int.mul_pos ha hb
