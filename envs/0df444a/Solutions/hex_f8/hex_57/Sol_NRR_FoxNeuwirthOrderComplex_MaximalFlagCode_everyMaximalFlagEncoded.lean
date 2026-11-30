-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.everyMaximalFlagEncoded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:55:16.6368+00:00
-- url     : https://prove2.me/submissions/c2d3861c-de47-4de5-add1-40f31e2653c4

import Definitions.hex_66.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepOne
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification

set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution (hp : Nat.Prime p) :
    EveryMaximalFlagEncoded hp := by
  intro s
  exact ⟨simplexToCode hp s, toSimplex_simplexToCode hp s⟩
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
