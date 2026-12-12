-- Prove2me | solution 2 for OV82.witness_n24_deficit1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:48:08.597093+00:00
-- url     : https://prove2.me/submissions/91e894cc-77eb-458f-9f7b-58dcb1c23978

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution :
    checkRowMoment (pascalRow 24) 0 [3, 4, 7, 9, 10, 11, 12, 13, 14, 20] = true := by rfl
