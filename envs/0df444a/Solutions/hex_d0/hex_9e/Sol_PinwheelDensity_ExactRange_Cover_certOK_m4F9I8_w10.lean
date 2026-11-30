-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:23:21.025031+00:00
-- url     : https://prove2.me/submissions/34c692fd-6e9f-4c82-b2ba-e638b334f427

import Definitions.hex_49.hex_cc.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W10 = true := by decide +kernel
