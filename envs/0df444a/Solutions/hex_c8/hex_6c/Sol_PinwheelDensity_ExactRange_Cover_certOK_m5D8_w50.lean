-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w50
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:50:55.859463+00:00
-- url     : https://prove2.me/submissions/897ae292-dab4-47cf-925b-d981015e0804

import Definitions.hex_61.hex_dd.Def_PinwheelDensity_ExactRange_Cert_m5D8_w50

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W50 = true := by decide +kernel
