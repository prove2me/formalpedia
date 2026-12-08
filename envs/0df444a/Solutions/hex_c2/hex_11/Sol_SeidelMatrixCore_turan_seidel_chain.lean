-- Prove2me | solution 1 for SeidelMatrixCore.turan_seidel_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:00:45.038475+00:00
-- url     : https://prove2.me/submissions/5c8c0023-55f8-4c9a-b11c-dd43360ad986

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (n m : Nat) :
    (2 * m - 1) ∣ (2 * m - 1) * ((n - 2) * m + 1) :=
  Nat.dvd_mul_right (2 * m - 1) ((n - 2) * m + 1)
