-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:00:15.634902+00:00
-- url     : https://prove2.me/submissions/19b61224-4e95-412c-83e6-5dee3d482f7d

import Definitions.hex_b4.hex_97.Def_PinwheelDensity_ExactRange_Cert_m5D8_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W1 = true := by decide +kernel
