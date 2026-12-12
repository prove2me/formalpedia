-- Prove2me | solution 1 for OV98.deltaMat_4_Y3_oplus_I1_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:54:32.342965+00:00
-- url     : https://prove2.me/submissions/b8384177-7544-46d7-9037-78fdcd0ad34e

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution :
    deltaMat 4 (blockDiag 3 (sym3 2 2 2 (-1) (-1) (-1)) (fun _ _ => 3)) = 0 := by
  decide
