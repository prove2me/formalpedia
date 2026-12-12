-- Prove2me | solution 1 for RleRelaxationV3.qDen_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:54:24.487246+00:00
-- url     : https://prove2.me/submissions/38c91d57-2510-4cc6-9a46-5b20492fd92e

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a : Q) : (0 : Int) < (a.den : Int) := by exact_mod_cast a.hden
