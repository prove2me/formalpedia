-- Prove2me | solution 1 for ForestMassGapCerts.cert_su3_4d_be_forest4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:50:19.016522+00:00
-- url     : https://prove2.me/submissions/634bd35e-38d5-4a45-a24b-97da650f69fc

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution :
    4 * 3 * 249 < 9 * 1000 ∧ 12 * cBE_num 249 < cBE_den 3 4 249 1000 := by
  unfold cBE_num cBE_den; decide
