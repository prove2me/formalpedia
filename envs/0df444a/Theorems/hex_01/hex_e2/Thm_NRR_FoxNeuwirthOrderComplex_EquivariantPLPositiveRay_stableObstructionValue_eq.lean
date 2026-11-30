-- Prove2me | Theorems.hex_01.hex_e2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPLPositiveRay_stableObstructionValue_eq
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.stableObstructionValue_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:05.965159+00:00
-- url     : https://prove2.me/theorems/01e26a40-611e-59c2-be76-6dacffa4c35c
-- title:
--   Equivariant PLPositive Ray: stable Obstruction Value eq
-- statement:
--   The chosen stable count agrees with every stable approximation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableObstructionCount.lean#L62-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableObstructionCount.lean#L62-L69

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPLPositiveRay.stableObstructionValue_eq
    (HPL : StableHomotopyInvarianceTheorem)
    (hp : Nat.Prime p) (F : ZeroFreeMap hp)
    (A : StableRegularApproximation hp F.map) :
    stableObstructionValue hp F = A.zeroCount := by sorry
