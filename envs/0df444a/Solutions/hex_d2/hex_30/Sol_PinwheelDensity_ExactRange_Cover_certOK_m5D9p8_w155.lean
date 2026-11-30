-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w155
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.649139+00:00
-- url     : https://prove2.me/submissions/9eb9a375-042d-4647-80a5-c07a6c558fca

import Definitions.hex_4f.hex_30.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w155

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W155 = true := by decide +kernel
