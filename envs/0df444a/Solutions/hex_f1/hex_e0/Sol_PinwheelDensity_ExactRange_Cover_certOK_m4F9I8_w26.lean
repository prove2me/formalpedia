-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:21:04.294693+00:00
-- url     : https://prove2.me/submissions/5ec7ba57-e813-4d72-ac9b-5036bca732ea

import Definitions.hex_cc.hex_fb.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W26 = true := by decide +kernel
