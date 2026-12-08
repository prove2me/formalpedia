-- Prove2me | solution 1 for SignedLaplacianCore.biclique_k2b_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:02:33.794759+00:00
-- url     : https://prove2.me/submissions/86e45c8c-604f-4089-a335-929205025bea

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (b : Nat) :
    2 ∣ (2 * (b - 1)) :=
  Nat.dvd_mul_right 2 (b - 1)
