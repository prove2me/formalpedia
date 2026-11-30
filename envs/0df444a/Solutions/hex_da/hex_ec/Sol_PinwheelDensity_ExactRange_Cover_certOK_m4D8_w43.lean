-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w43
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:11.498551+00:00
-- url     : https://prove2.me/submissions/efc3fe63-78eb-4914-af83-87ccf16c1fde

import Definitions.hex_29.hex_bd.Def_PinwheelDensity_ExactRange_Cert_m4D8_w43

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W43 = true := by decide +kernel
