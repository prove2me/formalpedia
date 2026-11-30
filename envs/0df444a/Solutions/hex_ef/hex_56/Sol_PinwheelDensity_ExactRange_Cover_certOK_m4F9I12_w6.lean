-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:01:31.989467+00:00
-- url     : https://prove2.me/submissions/686101c0-86d8-4bec-bfeb-cf6f76989cb4

import Definitions.hex_48.hex_46.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I12W6 = true := by decide +kernel
