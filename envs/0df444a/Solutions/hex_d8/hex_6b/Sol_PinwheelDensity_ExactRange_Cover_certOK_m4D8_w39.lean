-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:57:05.717668+00:00
-- url     : https://prove2.me/submissions/84dd6671-9cf4-4eca-b5dc-d7d172dc0a7c

import Definitions.hex_94.hex_f4.Def_PinwheelDensity_ExactRange_Cert_m4D8_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W39 = true := by decide +kernel
