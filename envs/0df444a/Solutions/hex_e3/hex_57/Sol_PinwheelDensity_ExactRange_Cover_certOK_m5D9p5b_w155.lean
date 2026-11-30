-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w155
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.486597+00:00
-- url     : https://prove2.me/submissions/60319b5f-97a9-4c4f-adea-034050b01a43

import Definitions.hex_ea.hex_6d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w155

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW155 = true := by decide +kernel
