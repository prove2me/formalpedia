-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:26:47.010269+00:00
-- url     : https://prove2.me/submissions/9e42a77d-f639-4f26-9e72-831c621a1d57

import Definitions.hex_a8.hex_f4.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW24 = true := by decide +kernel
