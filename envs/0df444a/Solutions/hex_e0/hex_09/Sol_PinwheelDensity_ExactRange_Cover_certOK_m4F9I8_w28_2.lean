-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:39:12.204734+00:00
-- url     : https://prove2.me/submissions/08801d73-574e-410d-aa30-aaf4978f7292

import Definitions.hex_ba.hex_93.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W28 = true := by decide +kernel
