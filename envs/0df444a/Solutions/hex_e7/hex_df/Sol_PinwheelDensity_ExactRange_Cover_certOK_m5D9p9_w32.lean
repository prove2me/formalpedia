-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:00:19.804923+00:00
-- url     : https://prove2.me/submissions/2a9d9136-8683-429d-914d-27aeeec8b694

import Definitions.hex_0d.hex_de.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W32 = true := by decide +kernel
