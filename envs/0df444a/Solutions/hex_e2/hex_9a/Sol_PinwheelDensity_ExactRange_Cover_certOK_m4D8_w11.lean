-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:06.504144+00:00
-- url     : https://prove2.me/submissions/89a5025f-74cb-4333-baef-bec24519130c

import Definitions.hex_ac.hex_f5.Def_PinwheelDensity_ExactRange_Cert_m4D8_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W11 = true := by decide +kernel
