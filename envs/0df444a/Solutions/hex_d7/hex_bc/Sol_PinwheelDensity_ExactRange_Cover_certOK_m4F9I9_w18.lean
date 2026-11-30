-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:31.969984+00:00
-- url     : https://prove2.me/submissions/8a9720cd-3e99-4358-8ac2-d6c6449dc308

import Definitions.hex_bd.hex_23.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W18 = true := by decide +kernel
