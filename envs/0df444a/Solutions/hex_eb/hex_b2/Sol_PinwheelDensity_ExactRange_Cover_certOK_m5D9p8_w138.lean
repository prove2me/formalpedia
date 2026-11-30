-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w138
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:32:43.266062+00:00
-- url     : https://prove2.me/submissions/267a9427-e5d6-49ff-bbcb-9fc81cdfea3c

import Definitions.hex_82.hex_e1.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w138

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W138 = true := by decide +kernel
