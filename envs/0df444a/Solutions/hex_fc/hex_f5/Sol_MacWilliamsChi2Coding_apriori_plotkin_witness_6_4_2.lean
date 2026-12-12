-- Prove2me | solution 1 for MacWilliamsChi2Coding.apriori_plotkin_witness_6_4_2
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:33:38.472215+00:00
-- url     : https://prove2.me/submissions/d0d94537-e21f-45e2-8e83-33a6639edd6c

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution :
    (16 : Int) * 1 > 3 * 5 ∧ (20 : Int) * 1 < 3 * 7 := by
  decide
