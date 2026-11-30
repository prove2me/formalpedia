-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w157
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:13.824291+00:00
-- url     : https://prove2.me/submissions/22c888f1-db10-4b06-aa40-6bc92dcf2c5c

import Definitions.hex_e6.hex_8c.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w157

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W157 = true := by decide +kernel
