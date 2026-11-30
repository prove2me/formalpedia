-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w44
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:15.964128+00:00
-- url     : https://prove2.me/submissions/aaa1ffab-bc0b-44a0-b048-da29e27d3009

import Definitions.hex_61.hex_1b.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w44

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W44 = true := by decide +kernel
