-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:36:48.446979+00:00
-- url     : https://prove2.me/submissions/45a9e2fe-4686-41de-ae01-c97abdcc16bc

import Definitions.hex_09.hex_75.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW8 = true := by decide +kernel
