-- Prove2me | solution 1 for SeidelMatrixCore.cycle_even_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:13:44.077211+00:00
-- url     : https://prove2.me/submissions/a04dc719-3ab7-4313-a91a-f32e191aff11

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (h g y : Nat) (h1 : h ∣ y) :
    h ∣ g * y :=
  Nat.dvd_trans h1 (Nat.dvd_mul_left y g)
