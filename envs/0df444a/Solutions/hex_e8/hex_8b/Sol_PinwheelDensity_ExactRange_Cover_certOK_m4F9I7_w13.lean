-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:04.151301+00:00
-- url     : https://prove2.me/submissions/77498412-8132-4e60-9fbf-776400d0bb65

import Definitions.hex_15.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W13 = true := by decide +kernel
