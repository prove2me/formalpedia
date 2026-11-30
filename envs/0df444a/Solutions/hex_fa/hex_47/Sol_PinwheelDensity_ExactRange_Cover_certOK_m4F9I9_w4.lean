-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:47:39.271022+00:00
-- url     : https://prove2.me/submissions/d393e034-b00b-4dad-b815-a1c98858de1a

import Definitions.hex_96.hex_a7.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W4 = true := by decide +kernel
