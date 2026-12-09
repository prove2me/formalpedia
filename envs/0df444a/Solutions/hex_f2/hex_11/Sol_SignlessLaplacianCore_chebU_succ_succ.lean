-- Prove2me | solution 1 for SignlessLaplacianCore.chebU_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:18:38.50176+00:00
-- url     : https://prove2.me/submissions/2a16fa8b-5f6d-40e9-b507-8fcb04b96468

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (k : Nat) : chebU (k + 2) = 4 * chebU (k + 1) - chebU k := by
  first | rfl | simp [chebU]
