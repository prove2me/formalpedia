-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w78
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.10431+00:00
-- url     : https://prove2.me/submissions/8be67357-aafc-4d81-bc03-c262cd69b98c

import Definitions.hex_24.hex_f3.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w78

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W78 = true := by decide +kernel
