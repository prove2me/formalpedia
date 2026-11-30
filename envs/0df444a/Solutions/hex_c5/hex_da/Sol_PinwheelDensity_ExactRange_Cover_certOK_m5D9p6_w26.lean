-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:19.242972+00:00
-- url     : https://prove2.me/submissions/0e7ecb72-b522-47ac-90b1-2ea9601e1253

import Definitions.hex_cb.hex_8e.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W26 = true := by decide +kernel
