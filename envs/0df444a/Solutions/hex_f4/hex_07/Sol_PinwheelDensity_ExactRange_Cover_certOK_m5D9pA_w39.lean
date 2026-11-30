-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:40:06.187593+00:00
-- url     : https://prove2.me/submissions/74d34361-8cbc-46f7-af0b-d6e166fe673f

import Definitions.hex_c7.hex_7a.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW39 = true := by decide +kernel
