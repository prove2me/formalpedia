-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.68181+00:00
-- url     : https://prove2.me/submissions/b91d1550-73c1-4a89-96df-f26c8f107e25

import Definitions.hex_57.hex_b7.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W8 = true := by decide +kernel
