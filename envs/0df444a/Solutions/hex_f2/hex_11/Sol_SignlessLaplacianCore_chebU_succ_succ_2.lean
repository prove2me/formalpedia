-- Prove2me | solution 2 for SignlessLaplacianCore.chebU_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:20:55.193247+00:00
-- url     : https://prove2.me/submissions/881937f1-3c67-4f75-bd1a-1e92aea73e3f

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (k : Nat) : chebU (k + 2) = 4 * chebU (k + 1) - chebU k := rfl
