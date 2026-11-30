-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w63
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:29.022767+00:00
-- url     : https://prove2.me/submissions/49c34bdf-8cce-48d7-a9c5-78b0319bf5a1

import Definitions.hex_a7.hex_7d.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w63

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W63 = true := by decide +kernel
