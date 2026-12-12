-- Prove2me | solution 2 for IsingPottsLadderV4.cert_ladder_benchmark_x2_y3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:49:26.855664+00:00
-- url     : https://prove2.me/submissions/33ea5b4a-cb64-40dc-98c1-3a4ae7cd8e23

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution :
    pEvenHom 2 1 3 1 9 = -72 ∧
    pEvenHom 2 1 3 1 3 = -24 ∧
    pEvenHom 2 1 3 1 15 = -48 ∧
    pEvenHom 2 1 3 1 27 = 216 := by
  decide
