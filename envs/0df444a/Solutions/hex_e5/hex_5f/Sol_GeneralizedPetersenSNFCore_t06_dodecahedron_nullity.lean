-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t06_dodecahedron_nullity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:02:22.548763+00:00
-- url     : https://prove2.me/submissions/8257c414-b556-4f57-a37b-a1114200fb9a

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution :
    nullityGP2A 10 = 4 ∧ gp2RankA 10 = 16 := by
  decide
