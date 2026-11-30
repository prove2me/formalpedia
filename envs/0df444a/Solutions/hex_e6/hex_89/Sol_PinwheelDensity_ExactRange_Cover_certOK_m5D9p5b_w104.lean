-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w104
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:37:35.501136+00:00
-- url     : https://prove2.me/submissions/a48758f2-5eff-47ab-9473-712590813efe

import Definitions.hex_a0.hex_3f.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w104

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW104 = true := by decide +kernel
