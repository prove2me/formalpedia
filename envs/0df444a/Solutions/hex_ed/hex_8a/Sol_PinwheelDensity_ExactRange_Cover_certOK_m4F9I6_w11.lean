-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:32:29.480239+00:00
-- url     : https://prove2.me/submissions/8a90fa88-9710-4103-8e52-811bcdb75d10

import Definitions.hex_15.hex_80.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W11 = true := by decide +kernel
