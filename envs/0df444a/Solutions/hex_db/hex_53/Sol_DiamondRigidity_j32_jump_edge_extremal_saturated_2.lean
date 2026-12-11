-- Prove2me | solution 2 for DiamondRigidity.j32_jump_edge_extremal_saturated
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:46:58.998529+00:00
-- url     : https://prove2.me/submissions/89c57028-bed1-4780-ad6c-fd9038b06044

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution : isDiamondSaturated2D 3 2 J32 = true := rfl
