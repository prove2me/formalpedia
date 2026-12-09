-- Prove2me | solution 1 for GeneralizedPetersenSNFCore.t16_gp3_signless_root_neg1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:04:54.796328+00:00
-- url     : https://prove2.me/submissions/3ed621da-ff29-452d-b5c5-0f639813298a

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem solution :
    (-1)^8 - 3*(-1)^7 + (-1)^6 - 3*(-1)^5 + 8*(-1)^4 - 3*(-1)^3 + (-1)^2 - 3*(-1) + 1 = 24 ∧
    (-1)^8 + 3*(-1)^7 + (-1)^6 + 3*(-1)^5 + 8*(-1)^4 + 3*(-1)^3 + (-1)^2 + 3*(-1) + 1 = 0 := by
  decide
