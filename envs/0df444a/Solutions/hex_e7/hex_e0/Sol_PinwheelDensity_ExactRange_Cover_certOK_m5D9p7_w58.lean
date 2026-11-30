-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w58
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.454139+00:00
-- url     : https://prove2.me/submissions/9607620b-0e07-4216-b2f0-f8c72f831556

import Definitions.hex_62.hex_8a.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w58

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W58 = true := by decide +kernel
