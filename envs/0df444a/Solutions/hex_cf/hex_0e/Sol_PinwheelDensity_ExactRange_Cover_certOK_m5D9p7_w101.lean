-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w101
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:47.980341+00:00
-- url     : https://prove2.me/submissions/4f95e990-d437-48df-89ca-55ff2dc20aa5

import Definitions.hex_91.hex_aa.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w101

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W101 = true := by decide +kernel
