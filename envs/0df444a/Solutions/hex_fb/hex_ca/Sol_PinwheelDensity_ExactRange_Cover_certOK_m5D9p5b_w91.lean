-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w91
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:37:35.572901+00:00
-- url     : https://prove2.me/submissions/783ed4db-0f55-4c3d-a5d6-83e40dcc46c9

import Definitions.hex_98.hex_9b.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w91

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW91 = true := by decide +kernel
