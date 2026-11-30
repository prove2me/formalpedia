-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:55:09.651148+00:00
-- url     : https://prove2.me/submissions/9e8f8c78-3bed-4af3-b671-442e1a4b1a33

import Definitions.hex_93.hex_34.Def_PinwheelDensity_ExactRange_Cert_m5D8_w24

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W24 = true := by decide +kernel
