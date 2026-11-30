-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w94
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:46.617691+00:00
-- url     : https://prove2.me/submissions/e3056fcc-2ea6-41fa-bb33-354f0c0bd3bd

import Definitions.hex_cd.hex_1b.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w94

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W94 = true := by decide +kernel
