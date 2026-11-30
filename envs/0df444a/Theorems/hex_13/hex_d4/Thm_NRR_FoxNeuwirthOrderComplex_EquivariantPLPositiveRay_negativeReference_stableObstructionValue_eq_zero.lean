-- Prove2me | Theorems.hex_13.hex_d4.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPLPositiveRay_negativeReference_stableObstructionValue_eq_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.negativeReference_stableObstructionValue_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:54.728253+00:00
-- url     : https://prove2.me/theorems/13d4f30e-0ff9-519a-a879-e4664cc93b5a
-- title:
--   Equivariant PLPositive Ray: negative Reference stable Obstruction Value eq zero
-- statement:
--   The stable negative-reference obstruction value vanishes.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableObstructionCount.lean#L183-L188
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableObstructionCount.lean#L183-L188

import Definitions.hex_c6.hex_e7.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZeroFreeMaps
import Definitions.hex_13.hex_ac.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismStableRelativeBoundary
import Definitions.hex_d0.hex_72.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableObstructionCount
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open Geometry
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay
variable {p : Nat}
open EquivariantCoordinateHomotopy
open EquivariantPrismStableRelativeBoundary
open RefinedAffineMap

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.negativeReference_stableObstructionValue_eq_zero
    (HPL : StableHomotopyInvarianceTheorem) (hp : Nat.Prime p) :
    stableObstructionValue hp (negativeReferenceZeroFreeMap hp) = 0 := by sorry
