-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.coefficient_bottomPartner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:49:37.6555+00:00
-- url     : https://prove2.me/submissions/59fc1357-24a7-4631-9cd6-4fafcef36b71

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
import Theorems.hex_8b.hex_48.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_firstCutLabels_ne
import Theorems.hex_29.hex_3a.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_permSignInt_swap_trans

set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution
    (hp : Nat.Prime p) (z : Code p) :
    coefficient (bottomPartner hp z) = - coefficient z := by
  unfold coefficient bottomPartner
  rw [permSignInt_swap_trans z.bottom _ _ (firstCutLabels_ne hp z)]
  ring
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
