-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:16:42.649726+00:00
-- url     : https://prove2.me/submissions/d7cec595-fa7f-426a-83eb-274f5a5d0db2

import Definitions.hex_ff.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m4D9_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W18 = true := by decide +kernel
