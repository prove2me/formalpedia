-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w122
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:09:17.575905+00:00
-- url     : https://prove2.me/submissions/ffa6c18b-101c-4b4b-8c6c-bfe3a9cfccc7

import Definitions.hex_25.hex_61.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w122

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W122 = true := by decide +kernel
