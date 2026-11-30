-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w135
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:22:59.323837+00:00
-- url     : https://prove2.me/submissions/661a91ee-73de-475c-a0a0-ada31791b9c9

import Definitions.hex_db.hex_44.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w135

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W135 = true := by decide +kernel
