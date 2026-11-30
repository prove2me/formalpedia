-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w64
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:30:09.705117+00:00
-- url     : https://prove2.me/submissions/f7eaab5a-5b98-4cce-a0f2-f8a91c45488a

import Definitions.hex_db.hex_e5.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW64 = true := by decide +kernel
