-- Prove2me | solution 1 for SignedLaplacianCore.biclique_bal_even_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:03:07.526135+00:00
-- url     : https://prove2.me/submissions/d3a1ac71-ff8b-4020-814a-6da59f9a7605

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (a : Nat) (ha : 4 ≤ a) :
    2 + 2 + (2 * a - 5) + 1 = 2 * a := by
  omega
