-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:57:19.861867+00:00
-- url     : https://prove2.me/submissions/e3908247-515f-48f0-863b-a2a05e7a5b14

import Definitions.hex_53.hex_45.Def_PinwheelDensity_ExactRange_Cert_m4D8_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W30 = true := by decide +kernel
