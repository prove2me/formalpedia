-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w91
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:48.228876+00:00
-- url     : https://prove2.me/submissions/7ee1292b-ddf2-46c8-bd08-20fbf32734e7

import Definitions.hex_34.hex_3d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w91

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W91 = true := by decide +kernel
