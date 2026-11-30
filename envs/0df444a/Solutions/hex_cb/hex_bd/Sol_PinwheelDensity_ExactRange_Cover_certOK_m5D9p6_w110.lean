-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w110
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:24:38.288168+00:00
-- url     : https://prove2.me/submissions/7379f1ea-7a95-4c61-ad4e-506df1a5fb66

import Definitions.hex_73.hex_db.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w110

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W110 = true := by decide +kernel
