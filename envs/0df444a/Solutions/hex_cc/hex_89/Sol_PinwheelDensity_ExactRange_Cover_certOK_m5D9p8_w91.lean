-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w91
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:12.81989+00:00
-- url     : https://prove2.me/submissions/90164d3a-d62b-43ad-ae7f-a96164b480ce

import Definitions.hex_6c.hex_1e.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w91

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W91 = true := by decide +kernel
