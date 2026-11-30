-- Prove2me | Theorems.hex_1f.hex_98.Thm_NRR_AffinePositiveRayBoundary_VertexMap_deviation_facetAffineValue_facetCoordinates
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.deviation_facetAffineValue_facetCoordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:23:28.417116+00:00
-- url     : https://prove2.me/theorems/1f989e75-1219-56eb-8286-2ffbb24d1727
-- title:
--   Vertex Map: deviation facet Affine Value facet Coordinates
-- statement:
--   Deviation values are likewise unchanged by facet-coordinate conversion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1522-L1527
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1522-L1527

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.deviation_facetAffineValue_facetCoordinates
    (hp : Nat.Prime p) (V : VertexMap p) (w : StandardSimplex p)
    (k : Fin (p + 1)) (hk : w k = 0) (q : Fin (p - 1)) :
    deviation hp (facetAffineValue V k (facetCoordinates hp w k hk)) q =
      deviation hp (affineValue V w) q := by sorry
