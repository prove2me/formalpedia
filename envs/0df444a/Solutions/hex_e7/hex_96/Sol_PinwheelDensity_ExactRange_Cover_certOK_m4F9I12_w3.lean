-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:01:31.107149+00:00
-- url     : https://prove2.me/submissions/e735841e-4975-4013-a9a8-160c51913d87

import Definitions.hex_2a.hex_be.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I12W3 = true := by decide +kernel
