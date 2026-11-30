-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w108
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:53.218923+00:00
-- url     : https://prove2.me/submissions/aa0f4667-6ca5-46d7-b64e-6ce450d496b8

import Definitions.hex_43.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w108

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W108 = true := by decide +kernel
