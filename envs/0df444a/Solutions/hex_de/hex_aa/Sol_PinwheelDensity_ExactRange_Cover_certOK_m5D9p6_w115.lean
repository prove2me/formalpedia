-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w115
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:37:05.456104+00:00
-- url     : https://prove2.me/submissions/39bd0260-5028-4765-ac46-215b910a61c0

import Definitions.hex_de.hex_52.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w115

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W115 = true := by decide +kernel
