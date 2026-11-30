-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w163
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:35:13.984317+00:00
-- url     : https://prove2.me/submissions/a3073859-e403-44b0-a875-b577f4c14b8c

import Definitions.hex_a9.hex_63.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w163

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW163 = true := by decide +kernel
