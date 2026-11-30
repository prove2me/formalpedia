-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w65
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:09:38.28407+00:00
-- url     : https://prove2.me/submissions/9fd7b32a-3402-4aba-99a7-401a8361cd35

import Definitions.hex_94.hex_e9.Def_PinwheelDensity_ExactRange_Cert_m5D8_w65

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W65 = true := by decide +kernel
