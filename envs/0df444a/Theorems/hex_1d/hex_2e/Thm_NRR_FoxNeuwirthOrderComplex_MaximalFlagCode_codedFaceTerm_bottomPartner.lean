-- Prove2me | Theorems.hex_1d.hex_2e.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_codedFaceTerm_bottomPartner
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.codedFaceTerm_bottomPartner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:45.968584+00:00
-- url     : https://prove2.me/theorems/1d2eaaf2-7c39-59b1-9ec9-51c89598b088
-- title:
--   Maximal Flag Code: coded Face Term bottom Partner
-- statement:
--   The bottom partner negates the complete bottom-face summand, including its support predicate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L65-L85
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagSourceCancellation.lean#L65-L85

import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
open TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.codedFaceTerm_bottomPartner
    (hp : Nat.Prime p)
    (target : Simplex p (p - 2))
    (z : Code p) :
    codedFaceTerm hp target bottomDelIdx (bottomPartner hp z) =
      - codedFaceTerm hp target bottomDelIdx z := by sorry
