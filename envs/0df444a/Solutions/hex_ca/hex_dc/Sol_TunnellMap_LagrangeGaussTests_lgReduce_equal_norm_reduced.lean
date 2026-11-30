-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.lgReduce_equal_norm_reduced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:11:20.914756+00:00
-- url     : https://prove2.me/submissions/0ead2212-6b42-4acb-94e2-18c09b3d6f59

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
import Theorems.hex_b6.hex_4a.Thm_TunnellMap_LagrangeGaussTests_lgReduce_equal_norm

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution :
    IsReducedPair (lgReduce ⟨1, 0, 0⟩ ⟨0, 1, 0⟩) := by
  rw [lgReduce_equal_norm]
  exact ⟨by decide, by decide⟩
end TunnellMap.LagrangeGaussTests
