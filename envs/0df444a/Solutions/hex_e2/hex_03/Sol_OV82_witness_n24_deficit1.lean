-- Prove2me | solution 1 for OV82.witness_n24_deficit1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:46:14.476378+00:00
-- url     : https://prove2.me/submissions/08499312-95d9-4fd2-8bb5-520a239e9df4

import Mathlib
import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution :
    checkRowMoment (pascalRow 24) 0 [3, 4, 7, 9, 10, 11, 12, 13, 14, 20] = true := by decide +kernel
