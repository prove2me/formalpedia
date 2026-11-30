-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:33:50.270698+00:00
-- url     : https://prove2.me/submissions/88c7d912-0f0c-45e7-8dbe-8b6cf8996b3a

import Definitions.hex_b8.hex_7f.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW1 = true := by decide +kernel
