-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.547014+00:00
-- url     : https://prove2.me/submissions/7bcc38a9-3770-4668-9daf-3b8fa27295d3

import Definitions.hex_b5.hex_ba.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W23 = true := by decide +kernel
