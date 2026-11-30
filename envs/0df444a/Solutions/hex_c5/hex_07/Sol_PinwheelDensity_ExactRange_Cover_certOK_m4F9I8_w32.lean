-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:07.764285+00:00
-- url     : https://prove2.me/submissions/44154261-1842-4577-aee1-ea26e1644c1d

import Definitions.hex_54.hex_90.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W32 = true := by decide +kernel
