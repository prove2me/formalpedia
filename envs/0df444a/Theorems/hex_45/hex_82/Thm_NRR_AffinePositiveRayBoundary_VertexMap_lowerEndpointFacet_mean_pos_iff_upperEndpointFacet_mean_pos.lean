-- Prove2me | Theorems.hex_45.hex_82.Thm_NRR_AffinePositiveRayBoundary_VertexMap_lowerEndpointFacet_mean_pos_iff_upperEndpointFacet_mean_pos
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.lowerEndpointFacet_mean_pos_iff_upperEndpointFacet_mean_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:23:48.214787+00:00
-- url     : https://prove2.me/theorems/458277ec-d9b0-5be8-810a-ae57f6ae193d
-- title:
--   Vertex Map: lower Endpoint Facet mean pos iff upper Endpoint Facet mean pos
-- statement:
--   Mean-sign constancy transferred to the two relative-interior facet representatives.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1894-L1906
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1894-L1906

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.lowerEndpointFacet_mean_pos_iff_upperEndpointFacet_mean_pos
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V) (havoid : AvoidsOrigin V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0) :
    0 < mean hp
        (facetAffineValue V (lowerEndpointIndex hp V hregular w)
          (lowerEndpointFacetPoint hp V hregular w)) ↔
      0 < mean hp
        (facetAffineValue V (upperEndpointIndex hp V hregular w)
          (upperEndpointFacetPoint hp V hregular w)) := by sorry
