-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:25.544036+00:00
-- url     : https://prove2.me/submissions/08221684-fa7e-4b6d-be99-9ef977eced8b

import Definitions.hex_88.hex_3c.Def_PinwheelDensity_ExactRange_Cert_m4D8_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W34 = true := by decide +kernel
