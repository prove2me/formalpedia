-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w130
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:38.642014+00:00
-- url     : https://prove2.me/submissions/51e62849-2ffa-47dd-a6a1-894bd0facbcb

import Definitions.hex_fb.hex_c7.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w130

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W130 = true := by decide +kernel
