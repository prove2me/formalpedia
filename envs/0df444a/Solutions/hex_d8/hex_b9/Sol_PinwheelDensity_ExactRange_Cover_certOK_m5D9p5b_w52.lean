-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w52
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:30:10.145012+00:00
-- url     : https://prove2.me/submissions/3bba52fa-ee23-477b-9595-810107947b9f

import Definitions.hex_66.hex_ca.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w52

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW52 = true := by decide +kernel
