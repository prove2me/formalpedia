-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:44.344923+00:00
-- url     : https://prove2.me/submissions/093b3cf9-7997-48a1-a6d2-5f5cc33df210

import Definitions.hex_bf.hex_47.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W27 = true := by decide +kernel
