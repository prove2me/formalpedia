-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.eQ_castSucc_ne_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:47:28.222486+00:00
-- url     : https://prove2.me/submissions/7f17475f-12b9-42da-afc2-433c355bb45d

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode

set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution (hp : Nat.Prime p) (i : Fin (p - 2)) :
    eQ hp i.castSucc ≠ eQ hp i.succ :=
  fun h => (ne_of_lt Fin.castSucc_lt_succ) ((eQ hp).injective h)
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
