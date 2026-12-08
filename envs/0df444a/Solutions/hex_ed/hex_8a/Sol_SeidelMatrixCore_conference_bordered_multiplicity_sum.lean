-- Prove2me | solution 1 for SeidelMatrixCore.conference_bordered_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:01:41.72053+00:00
-- url     : https://prove2.me/submissions/aa0ef215-e884-4e88-ac4e-6528fdbf7356

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (k : Nat) :
    (4 * k + 1 + 1) / 2 + (4 * k + 1 + 1) / 2 = 4 * k + 2 := by
  omega
