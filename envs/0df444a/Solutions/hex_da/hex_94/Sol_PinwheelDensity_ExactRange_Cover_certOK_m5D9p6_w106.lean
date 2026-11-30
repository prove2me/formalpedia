-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w106
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:51.401132+00:00
-- url     : https://prove2.me/submissions/800435a0-7e03-4d8b-b455-6cd0aa636a59

import Definitions.hex_cb.hex_1e.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w106

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W106 = true := by decide +kernel
