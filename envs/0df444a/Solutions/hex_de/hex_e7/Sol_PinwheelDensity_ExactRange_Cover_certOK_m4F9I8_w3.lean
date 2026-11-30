-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:11:59.544944+00:00
-- url     : https://prove2.me/submissions/93ba15cf-059f-4b49-9bbb-c3f0375fcdeb

import Definitions.hex_a1.hex_68.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W3 = true := by decide +kernel
