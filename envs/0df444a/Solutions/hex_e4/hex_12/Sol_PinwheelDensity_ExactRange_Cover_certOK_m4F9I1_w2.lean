-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I1_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:06:20.80427+00:00
-- url     : https://prove2.me/submissions/da05ebb3-180c-47d0-8274-eb1ce9dc41d0

import Definitions.hex_80.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I1W2 = true := by decide +kernel
