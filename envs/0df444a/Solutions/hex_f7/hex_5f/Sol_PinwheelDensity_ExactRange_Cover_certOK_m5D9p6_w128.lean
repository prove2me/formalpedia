-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w128
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:51.287329+00:00
-- url     : https://prove2.me/submissions/a7015154-f22e-45ba-95ea-6743ab8b80cb

import Definitions.hex_c0.hex_54.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w128

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W128 = true := by decide +kernel
