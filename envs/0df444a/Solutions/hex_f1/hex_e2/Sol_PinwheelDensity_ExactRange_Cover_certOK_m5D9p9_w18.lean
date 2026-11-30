-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:48:28.364576+00:00
-- url     : https://prove2.me/submissions/cc728675-283f-43f7-bcc5-c66771032fa1

import Definitions.hex_5b.hex_5b.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W18 = true := by decide +kernel
