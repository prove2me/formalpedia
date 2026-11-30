-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:29.691402+00:00
-- url     : https://prove2.me/submissions/da024f39-3157-404e-83a0-67d86d9acdf7

import Definitions.hex_08.hex_7d.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW18 = true := by decide +kernel
