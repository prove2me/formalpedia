-- Prove2me | solution 1 for SchattenCrouzeix.int_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:45:15.432333+00:00
-- url     : https://prove2.me/submissions/989cec5c-12d4-4778-8337-c60c0ead5d9c

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem solution {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb
