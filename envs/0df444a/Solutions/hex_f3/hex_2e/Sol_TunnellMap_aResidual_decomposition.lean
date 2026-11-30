-- Prove2me | solution 1 for TunnellMap.aResidual_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:15:06.436167+00:00
-- url     : https://prove2.me/submissions/80a09d76-822d-450b-9b21-ec04fc01c08e

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
import Theorems.hex_f4.hex_db.Thm_TunnellMap_FreeInvolution_signAct_signOf_canonicalRepresentative

set_option autoImplicit true
open TunnellMap
variable {n : ℤ}
namespace TunnellMap
theorem _root_.solution {n : ℤ} (hnpos : 0 < n) (y : AResidual n) :
    signActA hnpos (aResidualSign hnpos y)
        (canonicalAResidualRepresentative hnpos
          ((aResidualInvolution n hnpos).orbit y)) = y :=
  (aResidualInvolution n hnpos).signAct_signOf_canonicalRepresentative
    aResidualLexKey aResidualLexKey_injective y
end TunnellMap
