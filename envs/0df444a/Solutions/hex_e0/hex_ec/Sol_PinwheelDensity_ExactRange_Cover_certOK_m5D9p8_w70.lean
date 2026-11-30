-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w70
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:11.474323+00:00
-- url     : https://prove2.me/submissions/4766bb78-731a-4753-b8e2-195136cae3c4

import Definitions.hex_fa.hex_ef.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w70

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W70 = true := by decide +kernel
