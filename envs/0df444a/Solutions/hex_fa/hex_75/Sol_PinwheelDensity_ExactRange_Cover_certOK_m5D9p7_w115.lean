-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w115
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:54.09708+00:00
-- url     : https://prove2.me/submissions/2d6effc4-5f89-4a42-82ea-c9df9b3cf18a

import Definitions.hex_59.hex_88.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w115

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W115 = true := by decide +kernel
