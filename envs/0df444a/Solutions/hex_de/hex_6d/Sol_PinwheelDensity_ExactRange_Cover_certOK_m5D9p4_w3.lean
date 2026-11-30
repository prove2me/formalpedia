-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:49:58.683225+00:00
-- url     : https://prove2.me/submissions/deded6d8-779a-4b7d-bf21-e065e370172b

import Definitions.hex_58.hex_7c.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W3 = true := by decide +kernel
