-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:23:46.486195+00:00
-- url     : https://prove2.me/submissions/5c7e3d4e-0dce-4590-b94f-63c425dd21b1

import Definitions.hex_93.hex_1d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW13 = true := by decide +kernel
