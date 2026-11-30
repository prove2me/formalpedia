-- Prove2me | solution 1 for TunnellMap.bResidualSign_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:10:46.505593+00:00
-- url     : https://prove2.me/submissions/6c091975-6d39-4526-97fa-97bce38dc2d1

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
import Theorems.hex_a7.hex_ce.Thm_TunnellMap_FreeInvolution_signOf_mem

set_option autoImplicit true
open TunnellMap
variable {n : ℤ}
namespace TunnellMap
theorem _root_.solution (x : BResidual n) :
    bResidualSign x = 1 ∨ bResidualSign x = -1 :=
  (bResidualInvolution n).signOf_mem _ x
end TunnellMap
