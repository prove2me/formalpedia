-- Prove2me | solution 1 for SignedLaplacianCore.prism_contraction_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T08:56:30.610508+00:00
-- url     : https://prove2.me/submissions/792f7926-0d4d-4b9c-aa5f-f654c6e17a9d

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (n : Nat) :
    n + n = 2 * n := by
  omega
