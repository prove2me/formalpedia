-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:08.563132+00:00
-- url     : https://prove2.me/submissions/b2a7910b-27ce-47f1-90eb-c24856996927

import Definitions.hex_c9.hex_4c.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W19 = true := by decide +kernel
