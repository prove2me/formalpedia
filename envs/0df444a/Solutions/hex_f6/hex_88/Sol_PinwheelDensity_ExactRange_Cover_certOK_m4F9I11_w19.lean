-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:40:55.661124+00:00
-- url     : https://prove2.me/submissions/fea5d753-97bc-4b49-b685-5e5665f623de

import Definitions.hex_08.hex_0c.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W19 = true := by decide +kernel
