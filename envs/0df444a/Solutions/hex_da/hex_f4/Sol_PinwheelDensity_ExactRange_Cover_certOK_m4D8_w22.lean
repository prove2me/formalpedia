-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:08.608711+00:00
-- url     : https://prove2.me/submissions/11d70f25-5150-4852-9f43-465d984d40aa

import Definitions.hex_e9.hex_66.Def_PinwheelDensity_ExactRange_Cert_m4D8_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W22 = true := by decide +kernel
