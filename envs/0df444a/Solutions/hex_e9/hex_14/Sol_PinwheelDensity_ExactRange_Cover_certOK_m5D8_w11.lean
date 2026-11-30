-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:39:39.834166+00:00
-- url     : https://prove2.me/submissions/7fd527b5-c144-4687-98de-60e61fd9331b

import Definitions.hex_7d.hex_e3.Def_PinwheelDensity_ExactRange_Cert_m5D8_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W11 = true := by decide +kernel
