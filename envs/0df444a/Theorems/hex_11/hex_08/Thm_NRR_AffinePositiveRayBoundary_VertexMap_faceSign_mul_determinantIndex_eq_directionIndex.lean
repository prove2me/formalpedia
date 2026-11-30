-- Prove2me | Theorems.hex_11.hex_08.Thm_NRR_AffinePositiveRayBoundary_VertexMap_faceSign_mul_determinantIndex_eq_directionIndex
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.faceSign_mul_determinantIndex_eq_directionIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:13.50015+00:00
-- url     : https://prove2.me/theorems/110875eb-2267-5060-b927-77d8a987fae3
-- title:
--   Vertex Map: face Sign mul determinant Index eq direction Index
-- statement:
--   The alternating determinant sign is the sign of the cofactor direction.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L2231-L2267
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L2231-L2267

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.faceSign_mul_determinantIndex_eq_directionIndex
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1)) :
    (-1 : ZMod p) ^ k.1 *
        FoxNeuwirthOrderComplex.AffineVertexMap.determinantIndex
          (facetDeterminant hp V k) =
      FoxNeuwirthOrderComplex.AffineVertexMap.determinantIndex
        (cofactorDirection hp V k) := by sorry
