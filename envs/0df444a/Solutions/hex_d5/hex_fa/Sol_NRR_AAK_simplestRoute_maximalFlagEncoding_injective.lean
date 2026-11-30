-- Prove2me | solution 1 for NRR.AAK.simplestRoute_maximalFlagEncoding_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:54:40.888228+00:00
-- url     : https://prove2.me/submissions/5ad13753-c749-46f0-a78d-c52908451158

import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
import Definitions.hex_66.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepOne

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.AAK
namespace NRR.AAK
theorem _root_.solution :
    ∀ {p : Nat} (hp : Nat.Prime p),
      Function.Injective
        (FoxNeuwirthOrderComplex.MaximalFlagCode.toSimplex hp) :=
  fun hp => FoxNeuwirthOrderComplex.MaximalFlagCode.toSimplex_injective hp
end NRR.AAK
