-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w99
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:50.819578+00:00
-- url     : https://prove2.me/submissions/7d8b0e2e-bca2-4d64-9988-73d79a70f091

import Definitions.hex_57.hex_9a.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w99

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W99 = true := by decide +kernel
