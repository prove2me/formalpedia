-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.lgQuot_tie_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:12:05.493468+00:00
-- url     : https://prove2.me/submissions/49fb701c-94ac-47c8-bade-a8057f5c8720

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : lgQuot ⟨1, 1, 0⟩ ⟨-1, 0, 0⟩ = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
