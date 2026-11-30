-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:07:50.976227+00:00
-- url     : https://prove2.me/submissions/47591eeb-c827-4159-a145-cc3f045f5c7c

import Definitions.hex_e6.hex_59.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W36 = true := by decide +kernel
