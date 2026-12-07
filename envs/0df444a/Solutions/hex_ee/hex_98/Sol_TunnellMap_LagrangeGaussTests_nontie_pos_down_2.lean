-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.nontie_pos_down
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:43.650801+00:00
-- url     : https://prove2.me/submissions/bbda315e-7c25-4070-84b6-a6d5ab541b85

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot 2 5 = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
