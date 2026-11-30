-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w64
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:19.906075+00:00
-- url     : https://prove2.me/submissions/97fb4ac7-66af-4cdb-b3f8-60f7aac5e366

import Definitions.hex_1f.hex_29.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W64 = true := by decide +kernel
