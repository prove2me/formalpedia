-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:11.352663+00:00
-- url     : https://prove2.me/submissions/c335c9b7-bdf6-4252-bcbe-c047c58c9228

import Definitions.hex_23.hex_55.Def_PinwheelDensity_ExactRange_Cert_m4D8_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W19 = true := by decide +kernel
