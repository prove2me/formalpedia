-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w153
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:33.408967+00:00
-- url     : https://prove2.me/submissions/bdb61583-7b1b-49a1-9d69-92476be5fe37

import Definitions.hex_66.hex_d1.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w153

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W153 = true := by decide +kernel
