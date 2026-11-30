-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w62
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:34:08.467146+00:00
-- url     : https://prove2.me/submissions/309c5f91-9cf2-4f8f-9691-9858c231237c

import Definitions.hex_f6.hex_35.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w62

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW62 = true := by decide +kernel
