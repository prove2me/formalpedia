-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:37.673508+00:00
-- url     : https://prove2.me/submissions/062d0e53-1959-46ef-b41f-f73419275f52

import Definitions.hex_e9.hex_7b.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW8 = true := by decide +kernel
