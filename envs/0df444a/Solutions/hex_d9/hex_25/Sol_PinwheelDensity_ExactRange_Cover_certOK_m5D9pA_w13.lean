-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:39:43.014055+00:00
-- url     : https://prove2.me/submissions/55956684-8145-4cc3-8dcc-39ed53d39568

import Definitions.hex_41.hex_46.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW13 = true := by decide +kernel
