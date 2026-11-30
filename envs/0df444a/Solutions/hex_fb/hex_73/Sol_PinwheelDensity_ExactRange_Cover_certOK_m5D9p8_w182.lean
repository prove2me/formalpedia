-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w182
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:45.902313+00:00
-- url     : https://prove2.me/submissions/776b08b9-50eb-4eea-81c7-aa7e9e60d18c

import Definitions.hex_96.hex_18.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w182

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W182 = true := by decide +kernel
