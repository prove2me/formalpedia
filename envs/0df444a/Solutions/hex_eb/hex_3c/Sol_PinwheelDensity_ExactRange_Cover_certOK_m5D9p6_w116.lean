-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w116
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:51.434235+00:00
-- url     : https://prove2.me/submissions/c035ec72-0f0e-4395-b123-0f79ee3f36f7

import Definitions.hex_5f.hex_14.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w116

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W116 = true := by decide +kernel
