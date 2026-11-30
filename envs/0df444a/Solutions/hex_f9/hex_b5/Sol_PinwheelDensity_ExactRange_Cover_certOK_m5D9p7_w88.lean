-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w88
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:48.226129+00:00
-- url     : https://prove2.me/submissions/85d75783-4092-44ff-97cb-1cd983cc476c

import Definitions.hex_5a.hex_f0.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w88

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W88 = true := by decide +kernel
