-- Prove2me | solution 1 for ForestMassGapCerts.cert_su3_6d_be_star
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:52:10.120799+00:00
-- url     : https://prove2.me/submissions/7c9ea809-5db7-4f08-aaee-8528ec9bb61d

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution :
    4 * 5 * 77 < 9 * 500 ∧ starContracts 6 (cBE_num 77) (cBE_den 3 6 77 500) := by
  unfold cBE_num cBE_den starContracts; decide
