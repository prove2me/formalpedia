-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w157
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:26:06.172884+00:00
-- url     : https://prove2.me/submissions/54805274-6916-4336-8008-6470ea88b10f

import Definitions.hex_21.hex_59.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w157

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW157 = true := by decide +kernel
