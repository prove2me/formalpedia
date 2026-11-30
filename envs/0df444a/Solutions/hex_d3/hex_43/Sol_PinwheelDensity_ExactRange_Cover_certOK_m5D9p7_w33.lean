-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:44.107684+00:00
-- url     : https://prove2.me/submissions/fdf7e835-1a23-4f8b-bce1-535fd76ecb90

import Definitions.hex_7e.hex_66.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W33 = true := by decide +kernel
