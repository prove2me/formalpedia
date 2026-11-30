-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w154
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.074193+00:00
-- url     : https://prove2.me/submissions/751012b0-9b56-4c02-bee8-3b0a74c60e37

import Definitions.hex_5e.hex_c8.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w154

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W154 = true := by decide +kernel
