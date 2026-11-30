-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w89
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:48.884569+00:00
-- url     : https://prove2.me/submissions/9aac0ac8-0db6-4d98-bd98-a0da5fc5fa5b

import Definitions.hex_47.hex_4e.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w89

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W89 = true := by decide +kernel
