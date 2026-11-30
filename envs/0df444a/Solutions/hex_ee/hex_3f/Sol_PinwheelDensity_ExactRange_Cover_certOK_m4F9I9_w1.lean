-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:47:39.326564+00:00
-- url     : https://prove2.me/submissions/1d3cec98-1f9a-4257-9908-08416b9367dc

import Definitions.hex_43.hex_f4.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W1 = true := by decide +kernel
