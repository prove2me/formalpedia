-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:04:26.451999+00:00
-- url     : https://prove2.me/submissions/e389dc3b-0c20-40ec-b207-f272e15a699f

import Definitions.hex_49.hex_f9.Def_PinwheelDensity_ExactRange_Cert_m5D8_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W8 = true := by decide +kernel
