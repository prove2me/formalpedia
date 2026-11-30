-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w81
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.475588+00:00
-- url     : https://prove2.me/submissions/3155d7ac-923f-49f9-8b58-39aa03ce9edd

import Definitions.hex_e3.hex_98.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w81

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW81 = true := by decide +kernel
