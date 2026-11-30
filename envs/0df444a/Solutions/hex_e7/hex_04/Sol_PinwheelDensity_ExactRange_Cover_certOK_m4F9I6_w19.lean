-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.876308+00:00
-- url     : https://prove2.me/submissions/262f43f5-42b4-45e0-b3c2-29fff235b464

import Definitions.hex_dd.hex_6f.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W19 = true := by decide +kernel
