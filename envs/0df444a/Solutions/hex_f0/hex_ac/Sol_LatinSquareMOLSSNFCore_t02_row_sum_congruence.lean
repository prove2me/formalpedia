-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t02_row_sum_congruence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:10:34.650718+00:00
-- url     : https://prove2.me/submissions/f03dc202-37ef-4d16-882a-90ff6acd598a

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution (n : Nat) (hn : 3 ≤ n) :
    1 + 1 + 2 * (n - 2) = 2 * (n - 1) := by
  omega
