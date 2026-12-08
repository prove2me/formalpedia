-- Prove2me | solution 2 for SignedLaplacianCore.prism_odd_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:04:43.586048+00:00
-- url     : https://prove2.me/submissions/b9399c72-97ab-4be8-bb92-b3dcc090bde1

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (r : Nat) :
    4 * r + 1 + 1 = 2 * (2 * r + 1) := by
  omega
