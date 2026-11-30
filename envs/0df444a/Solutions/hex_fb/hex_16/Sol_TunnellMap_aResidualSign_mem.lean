-- Prove2me | solution 1 for TunnellMap.aResidualSign_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:10:53.890743+00:00
-- url     : https://prove2.me/submissions/53548675-e01a-440f-b394-1659bfd60843

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
import Theorems.hex_a7.hex_ce.Thm_TunnellMap_FreeInvolution_signOf_mem

set_option autoImplicit true
open TunnellMap
variable {n : ℤ}
namespace TunnellMap
theorem _root_.solution {n : ℤ} (hnpos : 0 < n) (y : AResidual n) :
    aResidualSign hnpos y = 1 ∨ aResidualSign hnpos y = -1 :=
  (aResidualInvolution n hnpos).signOf_mem _ y
end TunnellMap
