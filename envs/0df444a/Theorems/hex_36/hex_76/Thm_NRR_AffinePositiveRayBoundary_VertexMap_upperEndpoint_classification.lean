-- Prove2me | Theorems.hex_36.hex_76.Thm_NRR_AffinePositiveRayBoundary_VertexMap_upperEndpoint_classification
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.upperEndpoint_classification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:23:04.05283+00:00
-- url     : https://prove2.me/theorems/36763a71-cf81-53f7-a397-2fe73ffbc3cb
-- title:
--   Vertex Map: upper Endpoint classification
-- statement:
--   Complete endpoint classification: the upper endpoint has one vanishing coordinate with negative
--   cofactor direction, and no other coordinate vanishes.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1412-L1426
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1412-L1426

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.upperEndpoint_classification
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0) :
    cofactorDirection hp V (upperEndpointIndex hp V hregular w) < 0 ∧
      lineCoordinate hp V w (upperParameter hp V hregular w)
          (upperEndpointIndex hp V hregular w) = 0 ∧
      ∀ j : Fin (p + 1),
        lineCoordinate hp V w (upperParameter hp V hregular w) j = 0 →
          j = upperEndpointIndex hp V hregular w := by sorry
