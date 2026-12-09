-- Prove2me | solution 1 for DistanceLaplacianCore.chebU_mod_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:02:14.361181+00:00
-- url     : https://prove2.me/submissions/6635e067-5158-43c7-b77c-e95e4004ea6e

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem solution (a : Nat) (k : Nat) :
    chebU a (k + 2) + chebU a k = (a : Int) * chebU a (k + 1) := by
  show (a : Int) * chebU a (k + 1) - chebU a k + chebU a k = (a : Int) * chebU a (k + 1)
  omega
