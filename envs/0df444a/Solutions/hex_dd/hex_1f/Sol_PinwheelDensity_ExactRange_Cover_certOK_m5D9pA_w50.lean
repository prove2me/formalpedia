-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w50
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:54:10.07443+00:00
-- url     : https://prove2.me/submissions/4282aeea-1e92-4f02-9d01-a40f64d1dbe5

import Definitions.hex_5c.hex_22.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w50

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW50 = true := by decide +kernel
