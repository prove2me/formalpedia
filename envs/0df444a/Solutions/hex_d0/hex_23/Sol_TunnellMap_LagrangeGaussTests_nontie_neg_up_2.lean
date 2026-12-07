-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.nontie_neg_up
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:11.498089+00:00
-- url     : https://prove2.me/submissions/95b01ca5-26d6-4097-b086-525d5275a982

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot (-2) 5 = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
