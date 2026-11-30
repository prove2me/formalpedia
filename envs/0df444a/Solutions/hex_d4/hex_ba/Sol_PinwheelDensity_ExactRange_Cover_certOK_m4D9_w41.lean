-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:03:17.214131+00:00
-- url     : https://prove2.me/submissions/e77edae4-a835-4c2d-8060-308220d9ee17

import Definitions.hex_83.hex_37.Def_PinwheelDensity_ExactRange_Cert_m4D9_w41

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W41 = true := by decide +kernel
