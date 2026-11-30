-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w55
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:22:08.191712+00:00
-- url     : https://prove2.me/submissions/fdb50ebb-96eb-44e1-8b7c-6542d4accf94

import Definitions.hex_03.hex_c7.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w55

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W55 = true := by decide +kernel
