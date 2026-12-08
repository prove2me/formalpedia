-- Prove2me | solution 1 for SignedLaplacianCore.clique_single_odd_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:00:40.247262+00:00
-- url     : https://prove2.me/submissions/cd2a7929-deed-4719-b22a-89f337bc9c3f

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (n : Nat) :
    n ∣ (4 * (n - 2) * n) :=
  Nat.dvd_mul_left n (4 * (n - 2))
