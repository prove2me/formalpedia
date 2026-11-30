-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:15.77384+00:00
-- url     : https://prove2.me/submissions/c83f1cee-c96e-4bcb-ae23-7d788a12d7ca

import Definitions.hex_90.hex_17.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W22 = true := by decide +kernel
