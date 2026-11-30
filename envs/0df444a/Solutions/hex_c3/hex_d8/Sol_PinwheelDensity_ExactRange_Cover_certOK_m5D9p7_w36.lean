-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:48.227723+00:00
-- url     : https://prove2.me/submissions/7e1dbd06-61e9-45cf-8bf4-6c76a8cc38f9

import Definitions.hex_d1.hex_ab.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W36 = true := by decide +kernel
