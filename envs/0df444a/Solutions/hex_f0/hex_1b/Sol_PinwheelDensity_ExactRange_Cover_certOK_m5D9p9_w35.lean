-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w35
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:51:18.804736+00:00
-- url     : https://prove2.me/submissions/b5f1ca59-6499-46a4-9dee-79de2e05992d

import Definitions.hex_9d.hex_cf.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w35

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W35 = true := by decide +kernel
