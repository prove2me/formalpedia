-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:01:33.570132+00:00
-- url     : https://prove2.me/submissions/35d5b7c9-646d-41e1-954d-7e3bcdbf77e8

import Definitions.hex_bc.hex_8e.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I12W1 = true := by decide +kernel
