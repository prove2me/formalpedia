-- Prove2me | solution 1 for TunnellMap.aResidualSign_signAct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T17:29:35.628589+00:00
-- url     : https://prove2.me/submissions/6fe98eeb-fee3-4222-8f2d-e106661d5d12

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
import Theorems.hex_d0.hex_cc.Thm_TunnellMap_FreeInvolution_signOf_signAct

set_option autoImplicit true
open TunnellMap
variable {n : ℤ}
namespace TunnellMap
theorem _root_.solution {n : ℤ} (hnpos : 0 < n) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (o : (aResidualInvolution n hnpos).Orbit) :
    aResidualSign hnpos
        (signActA hnpos σ (canonicalAResidualRepresentative hnpos o)) = σ :=
  (aResidualInvolution n hnpos).signOf_signAct aResidualLexKey
    aResidualLexKey_injective hσ o
end TunnellMap
