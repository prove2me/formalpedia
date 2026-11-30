-- Prove2me | Theorems.hex_12.hex_47.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_removalPartner_ne
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.removalPartner_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:47:41.035871+00:00
-- url     : https://prove2.me/theorems/1247079b-bb6b-545c-adad-4f36bf85f00d
-- title:
--   Maximal Flag Code: removal Partner ne
-- statement:
--   Removal-step pairing has no fixed points.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L214-L222
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagCode.lean#L214-L222

import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
set_option autoImplicit true
open NRR
open SphereOddDegree.AffineBarycentricSubdivision
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.removalPartner_ne
    (hp : Nat.Prime p) (i : Fin (p - 2)) (z : Code p) :
    removalPartner hp i z ≠ z := by sorry
