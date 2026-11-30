-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:37:30.42818+00:00
-- url     : https://prove2.me/submissions/27870c4f-ec87-4232-8db2-2000c3fd8e83

import Definitions.hex_5a.hex_b0.Def_PinwheelDensity_ExactRange_Cert_m5D8_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W22 = true := by decide +kernel
