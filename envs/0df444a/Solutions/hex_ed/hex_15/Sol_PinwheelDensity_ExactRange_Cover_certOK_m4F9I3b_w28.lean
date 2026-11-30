-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:56.636019+00:00
-- url     : https://prove2.me/submissions/6ad11108-2493-4643-9a34-0190ddc292a1

import Definitions.hex_8b.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW28 = true := by decide +kernel
