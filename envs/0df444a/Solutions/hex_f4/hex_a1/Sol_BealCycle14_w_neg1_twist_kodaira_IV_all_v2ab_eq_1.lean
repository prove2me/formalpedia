-- Prove2me | solution 1 for BealCycle14.w_neg1_twist_kodaira_IV_all_v2ab_eq_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:45:41.69355+00:00
-- url     : https://prove2.me/submissions/f6e75eaa-2f9d-4dcf-a4ce-79599dd5768a

import Definitions.hex_fb.hex_26.Def_BealCycle14_94SV37

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle14

theorem solution :
    checkKodairaIVAt2AllV2Eq1 = true := by
  decide
