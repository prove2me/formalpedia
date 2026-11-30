-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.nontie_pos_down
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:58:51.186302+00:00
-- url     : https://prove2.me/submissions/d4a82f72-4748-4243-9b86-613a42575072

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : nearestQuot 2 5 = 0 := by decide
end TunnellMap.LagrangeGaussTests
