-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w107
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.818175+00:00
-- url     : https://prove2.me/submissions/096c6196-49de-4944-87a7-9f22c84e4bf9

import Definitions.hex_8b.hex_63.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w107

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW107 = true := by decide +kernel
