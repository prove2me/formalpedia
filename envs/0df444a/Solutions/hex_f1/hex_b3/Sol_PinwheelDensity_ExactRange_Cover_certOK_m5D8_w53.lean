-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w53
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:52:28.163543+00:00
-- url     : https://prove2.me/submissions/2726a1e5-471f-41a7-9f52-467989eef42c

import Definitions.hex_99.hex_ba.Def_PinwheelDensity_ExactRange_Cert_m5D8_w53

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W53 = true := by decide +kernel
