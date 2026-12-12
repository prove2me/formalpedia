-- Prove2me | solution 1 for IsingPottsLadderV4.cert_ladder_benchmark_x2_y3
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:41:56.501385+00:00
-- url     : https://prove2.me/submissions/f07e1de2-df31-4463-991d-19179b959187

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution :
    pEvenHom 2 1 3 1 9 = -72 ∧
    pEvenHom 2 1 3 1 3 = -24 ∧
    pEvenHom 2 1 3 1 15 = -48 ∧
    pEvenHom 2 1 3 1 27 = 216 := by
  decide
