-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w88
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:35.387843+00:00
-- url     : https://prove2.me/submissions/5f256deb-4915-49c3-9bf9-d600e6f6d602

import Definitions.hex_cf.hex_39.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w88

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W88 = true := by decide +kernel
