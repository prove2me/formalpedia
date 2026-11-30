-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w109
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:44:33.876868+00:00
-- url     : https://prove2.me/submissions/9a2f6dac-2ac4-4b5c-8f17-9fffbf1435f5

import Definitions.hex_70.hex_50.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w109

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W109 = true := by decide +kernel
