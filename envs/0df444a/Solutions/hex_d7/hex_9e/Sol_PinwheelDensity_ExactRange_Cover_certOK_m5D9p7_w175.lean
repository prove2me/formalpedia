-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w175
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:46.339712+00:00
-- url     : https://prove2.me/submissions/623b0351-142c-4d0f-a56f-e8445c936b5f

import Definitions.hex_a1.hex_64.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w175

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W175 = true := by decide +kernel
