-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I12_w0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:01:32.206696+00:00
-- url     : https://prove2.me/submissions/4eb13a39-0319-43a5-9047-f6680411e155

import Definitions.hex_48.hex_da.Def_PinwheelDensity_ExactRange_Cert_m4F9I12_w0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I12W0 = true := by decide +kernel
