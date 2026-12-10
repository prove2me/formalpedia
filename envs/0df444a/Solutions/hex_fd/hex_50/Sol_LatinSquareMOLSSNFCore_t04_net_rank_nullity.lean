-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t04_net_rank_nullity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:11:07.933807+00:00
-- url     : https://prove2.me/submissions/95fdbbdd-e842-44dc-bf54-75d2591dff89

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution (n : Nat) (hn : 1 ≤ n) :
    netRank n + 2 = netCols n := by
  unfold netRank netCols
  omega
