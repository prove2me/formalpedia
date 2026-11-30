-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:43.552742+00:00
-- url     : https://prove2.me/submissions/f205dfd7-65f6-4ae4-86eb-45488140854e

import Definitions.hex_43.hex_0d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W20 = true := by decide +kernel
