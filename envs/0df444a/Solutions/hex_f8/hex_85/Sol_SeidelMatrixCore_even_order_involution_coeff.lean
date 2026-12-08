-- Prove2me | solution 1 for SeidelMatrixCore.even_order_involution_coeff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T18:59:48.59532+00:00
-- url     : https://prove2.me/submissions/c3320052-08b7-4f36-8da7-cfca8922d000

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (k : Nat) (hk : 1 ≤ k) :
    (2 * k - 2) % 2 = 0 := by
  omega
