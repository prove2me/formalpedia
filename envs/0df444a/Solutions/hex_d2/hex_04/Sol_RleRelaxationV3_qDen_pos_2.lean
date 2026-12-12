-- Prove2me | solution 2 for RleRelaxationV3.qDen_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:56:01.935834+00:00
-- url     : https://prove2.me/submissions/c71f0870-d787-4dda-a9b7-12b902ab4b61

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.hden; omega
