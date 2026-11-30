-- Prove2me | solution 1 for NRR.AAK.simplestRoute_topFlagCycle_complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:01:26.08085+00:00
-- url     : https://prove2.me/submissions/df6321a2-4b3c-46cf-bc7c-430fdd3bdb3f

import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_4e.hex_dd.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepTwo
import Theorems.hex_3b.hex_4a.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_topFlagCycle

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.AAK
namespace NRR.AAK
theorem _root_.solution :
    ∀ {p : Nat} (hp : Nat.Prime p),
      FoxNeuwirthOrderComplex.TopFlagSubdivision.boundary hp = 0 :=
  FoxNeuwirthOrderComplex.MaximalFlagCode.topFlagCycle
end NRR.AAK
