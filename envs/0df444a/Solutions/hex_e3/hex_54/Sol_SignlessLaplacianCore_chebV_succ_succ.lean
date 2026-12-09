-- Prove2me | solution 1 for SignlessLaplacianCore.chebV_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:18:36.187043+00:00
-- url     : https://prove2.me/submissions/c4ef8a77-3e86-4a5b-8fb4-fef264ac07d1

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (m : Nat) : chebV (m + 2) = 4 * chebV (m + 1) - chebV m := by
  first | rfl | simp [chebV]
