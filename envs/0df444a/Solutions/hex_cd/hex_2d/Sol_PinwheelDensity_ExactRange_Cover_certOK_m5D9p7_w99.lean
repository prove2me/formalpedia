-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w99
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:57.118452+00:00
-- url     : https://prove2.me/submissions/7902e28c-a248-4eef-83d6-3aa44817fa1a

import Definitions.hex_ea.hex_9d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w99

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W99 = true := by decide +kernel
