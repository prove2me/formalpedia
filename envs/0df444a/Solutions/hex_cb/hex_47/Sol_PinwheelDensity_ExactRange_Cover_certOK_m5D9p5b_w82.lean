-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w82
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.179307+00:00
-- url     : https://prove2.me/submissions/54596f77-7e50-4f10-ae0c-a09454c97ffa

import Definitions.hex_b9.hex_00.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w82

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW82 = true := by decide +kernel
