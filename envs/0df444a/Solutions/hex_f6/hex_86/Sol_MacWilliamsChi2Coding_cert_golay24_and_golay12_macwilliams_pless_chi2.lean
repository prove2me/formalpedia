-- Prove2me | solution 1 for MacWilliamsChi2Coding.cert_golay24_and_golay12_macwilliams_pless_chi2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:43:06.737859+00:00
-- url     : https://prove2.me/submissions/c03df334-5807-4526-b3f9-699dd79eb056

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution :
    checkMacWilliams 24 12 2 A_golay24 A_golay24 = true ∧
    checkPlessMoments 24 12 2 A_golay24 A_golay24 = true ∧
    checkChi2Parseval 24 12 2 A_golay24 A_golay24 = true ∧
    checkMacWilliams 12 6 3 A_golay12_3 A_golay12_3 = true ∧
    checkPlessMoments 12 6 3 A_golay12_3 A_golay12_3 = true ∧
    checkChi2Parseval 12 6 3 A_golay12_3 A_golay12_3 = true := by
  decide
