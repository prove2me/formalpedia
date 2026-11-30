-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:35:08.336275+00:00
-- url     : https://prove2.me/submissions/6786ad67-bfbe-4576-a343-911b9e97da3f

import Definitions.hex_11.hex_d3.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW4 = true := by decide +kernel
