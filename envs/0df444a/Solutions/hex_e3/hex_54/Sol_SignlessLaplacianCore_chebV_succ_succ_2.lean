-- Prove2me | solution 2 for SignlessLaplacianCore.chebV_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:21:11.784763+00:00
-- url     : https://prove2.me/submissions/500a34a7-ac0f-427c-a26c-f49eddfcf46a

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (m : Nat) : chebV (m + 2) = 4 * chebV (m + 1) - chebV m := rfl
