-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w64
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:59:55.3212+00:00
-- url     : https://prove2.me/submissions/83fcd82e-1c43-471c-a863-b0c293d57e10

import Definitions.hex_ac.hex_42.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W64 = true := by decide +kernel
