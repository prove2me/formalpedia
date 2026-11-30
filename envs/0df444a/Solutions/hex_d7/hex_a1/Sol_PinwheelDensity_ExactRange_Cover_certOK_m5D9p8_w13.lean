-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:46.107057+00:00
-- url     : https://prove2.me/submissions/093f6a91-3ac6-48ba-8020-c4931978c636

import Definitions.hex_8c.hex_33.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W13 = true := by decide +kernel
