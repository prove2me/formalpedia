-- Prove2me | Theorems.hex_45.hex_ac.Thm_NRR_AffinePositiveRayBoundary_VertexMap_fullSimplexOfFacet_pos_of_ne
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.fullSimplexOfFacet_pos_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:12.15059+00:00
-- url     : https://prove2.me/theorems/45ac1c20-6415-5c2e-8352-622f2d220c03
-- title:
--   Vertex Map: full Simplex Of Facet pos of ne
-- statement:
--   An interior facet point is strictly positive at every full-simplex coordinate other than the
--   inserted zero coordinate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1580-L1587
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1580-L1587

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.fullSimplexOfFacet_pos_of_ne
    (hp : Nat.Prime p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1))
    (hu : StandardSimplex.IsInterior u)
    (j : Fin (p + 1)) (hj : j ≠ k) :
    0 < fullSimplexOfFacet hp k u j := by sorry
