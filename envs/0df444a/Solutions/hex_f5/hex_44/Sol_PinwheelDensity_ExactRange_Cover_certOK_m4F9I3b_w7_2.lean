-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:08.724186+00:00
-- url     : https://prove2.me/submissions/272d71d2-1632-4de8-9fac-f3000e30a9e1

import Definitions.hex_69.hex_01.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW7 = true := by decide +kernel
