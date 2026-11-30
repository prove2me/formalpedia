-- Prove2me | Theorems.hex_00.hex_3e.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPLPositiveRay_positiveReference_stableObstructionValue_ne_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.positiveReference_stableObstructionValue_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:27.592877+00:00
-- url     : https://prove2.me/theorems/003e6d5e-2e36-5aba-8754-8a11afebe9fa
-- title:
--   Equivariant PLPositive Ray: positive Reference stable Obstruction Value ne zero
-- statement:
--   The stable positive-reference obstruction value is nonzero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableObstructionCount.lean#L191-L198
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableObstructionCount.lean#L191-L198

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.positiveReference_stableObstructionValue_ne_zero
    (HPL : StableHomotopyInvarianceTheorem)
    (hp : Nat.Prime p) :
    stableObstructionValue hp (positiveReferenceZeroFreeMap hp) ≠ 0 := by sorry
