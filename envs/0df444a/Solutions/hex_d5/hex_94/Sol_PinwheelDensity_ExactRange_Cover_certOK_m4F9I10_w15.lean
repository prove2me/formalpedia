-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:43:15.468938+00:00
-- url     : https://prove2.me/submissions/b336e4e3-f5c6-4faf-aad2-e11604d420bf

import Definitions.hex_35.hex_d7.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W15 = true := by decide +kernel
