-- Prove2me | solution 1 for GeneralizedQuadrangleSNFCore.t09_distance_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:47:42.232353+00:00
-- url     : https://prove2.me/submissions/cfd63b05-6592-4395-92a7-f43a4cc5b7b5

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem solution (s t : Nat) (ht : t >= 1) :
    (s + 1) + (t - 1) = s + t := by omega
