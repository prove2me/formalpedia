-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w53
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:29.393517+00:00
-- url     : https://prove2.me/submissions/f0d31440-5716-4bce-9366-74a17538c389

import Definitions.hex_b1.hex_51.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w53

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W53 = true := by decide +kernel
