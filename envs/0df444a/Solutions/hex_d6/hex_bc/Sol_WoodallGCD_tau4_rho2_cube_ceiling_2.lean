-- Prove2me | solution 2 for WoodallGCD.tau4_rho2_cube_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:52:14.75954+00:00
-- url     : https://prove2.me/submissions/490b0cc9-0a32-42b8-9e44-6c2f01a3024c

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (phi : Int) (h : 3 * phi ≥ -1) : phi ≥ 0 := by omega
