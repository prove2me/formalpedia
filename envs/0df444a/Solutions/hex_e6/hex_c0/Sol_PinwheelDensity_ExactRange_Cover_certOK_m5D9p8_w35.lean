-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:09.260301+00:00
-- url     : https://prove2.me/submissions/75af582e-736d-43af-b67c-6bd51d791dde

import Definitions.hex_f4.hex_fd.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W35 = true := by decide +kernel
