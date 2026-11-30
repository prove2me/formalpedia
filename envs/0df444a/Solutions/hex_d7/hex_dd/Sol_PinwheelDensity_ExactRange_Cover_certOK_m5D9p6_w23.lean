-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:13:42.286471+00:00
-- url     : https://prove2.me/submissions/ffd1ff4e-4454-492f-a306-1ffb6740316d

import Definitions.hex_b2.hex_06.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W23 = true := by decide +kernel
