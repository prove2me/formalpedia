-- Prove2me | Theorems.hex_0a.hex_58.Thm_NRR_AffinePositiveRayBoundary_VertexMap_GeneralPosition_toPositiveRayGeneralPosition
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.GeneralPosition.toPositiveRayGeneralPosition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:13:46.377194+00:00
-- url     : https://prove2.me/theorems/0a58ea7c-2933-5e41-b74e-02de7bfaa14a
-- title:
--   General Position: to Positive Ray General Position
-- statement:
--   Unrestricted codimension-two avoidance implies the positive-ray-relative condition.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L153-L160
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L153-L160

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open NRR.AffinePositiveRayBoundary
variable {p : Nat}
open NRR.AffinePositiveRayBoundary.VertexMap

theorem NRR.AffinePositiveRayBoundary.VertexMap.GeneralPosition.toPositiveRayGeneralPosition
    {hp : Nat.Prime p} {V : VertexMap p}
    (hgp : GeneralPosition hp V) : PositiveRayGeneralPosition hp V := by sorry
