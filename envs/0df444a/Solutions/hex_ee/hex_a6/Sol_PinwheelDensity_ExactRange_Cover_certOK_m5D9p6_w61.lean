-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w61
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:11.530348+00:00
-- url     : https://prove2.me/submissions/9c78a8a6-b385-4a9e-97f4-04d99b64a80f

import Definitions.hex_dd.hex_d1.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w61

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W61 = true := by decide +kernel
