-- Prove2me | solution 1 for DiamondRigidity.j32_jump_edge_extremal_saturated
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:43:53.264104+00:00
-- url     : https://prove2.me/submissions/b7f16c21-92d6-4b2b-a44a-db1784ed657c

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution : isDiamondSaturated2D 3 2 J32 = true := by decide
