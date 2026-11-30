-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:40:06.382127+00:00
-- url     : https://prove2.me/submissions/55fd482e-db93-43e0-88af-a96f5ecf1311

import Definitions.hex_39.hex_a6.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW17 = true := by decide +kernel
