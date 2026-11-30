-- Prove2me | solution 1 for NRR.AAK.simplestRoute_codeIndexedInternalCancellation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:58:07.240123+00:00
-- url     : https://prove2.me/submissions/9c9adcc8-4682-4920-abf7-147c0ae6fdac

import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
import Theorems.hex_d1.hex_ec.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_codedDeletionCoefficient_internal_eq_zero

set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.AAK
namespace NRR.AAK
theorem _root_.solution :
    ∀ {p : Nat} (hp : Nat.Prime p)
      (target : FoxNeuwirthOrderComplex.Simplex p (p - 2))
      (k : Fin ((p - 2) + 2)),
      k.1 < p - 1 →
      FoxNeuwirthOrderComplex.MaximalFlagCode.codedDeletionCoefficient hp target k = 0 :=
  fun hp target k hk =>
    FoxNeuwirthOrderComplex.MaximalFlagCode.codedDeletionCoefficient_internal_eq_zero
      hp target k hk
end NRR.AAK
