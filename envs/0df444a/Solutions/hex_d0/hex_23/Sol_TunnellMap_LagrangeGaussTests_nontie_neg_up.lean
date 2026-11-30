-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.nontie_neg_up
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:03:30.833832+00:00
-- url     : https://prove2.me/submissions/236776f1-5b7f-4513-b573-deef3522f2b3

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : nearestQuot (-2) 5 = 0 := by decide
end TunnellMap.LagrangeGaussTests
