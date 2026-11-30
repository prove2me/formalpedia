-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w83
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:32:34.907988+00:00
-- url     : https://prove2.me/submissions/26598d7c-2bba-40dc-8218-b9d18f86cad1

import Definitions.hex_2e.hex_d1.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w83

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W83 = true := by decide +kernel
