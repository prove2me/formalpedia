-- Prove2me | solution 1 for YoungMultichainReciprocity.B3_table1_and_m5_exact_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:50:45.122072+00:00
-- url     : https://prove2.me/submissions/d6f99e2f-6059-44bf-8a39-0f0842533646

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem solution :
    B3Scaled 2 * 648 = 49 * (2 ^ 8 * 3 ^ 8 : Int) ∧
    B3Scaled 3 * 34992 = 1579 * (2 ^ 11 * 3 ^ 11 : Int) ∧
    B3Scaled 4 * 2519424 = 77423 * (2 ^ 14 * 3 ^ 14 : Int) ∧
    B3Scaled 5 * 136048896 = 3078551 * (2 ^ 17 * 3 ^ 17 : Int) := by
  decide
