-- Prove2me | Theorems.hex_29.hex_3a.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_permSignInt_swap_trans
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.permSignInt_swap_trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:47:11.634692+00:00
-- url     : https://prove2.me/theorems/293a516e-f4f6-56a7-aaf3-c0cb64b20a38
-- title:
--   Maximal Flag Code: perm Sign Int swap trans
-- statement:
--   Any nontrivial transposition negates the integer permutation sign.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L160-L167
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L160-L167

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.permSignInt_swap_trans
    {n : Nat} (sigma : Equiv.Perm (Fin n)) (i j : Fin n) (hij : i ≠ j) :
    permSignInt ((Equiv.swap i j).trans sigma) = - permSignInt sigma := by sorry
