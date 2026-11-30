-- Prove2me | Theorems.hex_44.hex_7a.Thm_NRR_AffinePositiveRayBoundary_VertexMap_fullSimplexOfFacet_positiveRayData
-- name    : NRR.AffinePositiveRayBoundary.VertexMap.fullSimplexOfFacet_positiveRayData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:23:36.276496+00:00
-- url     : https://prove2.me/theorems/447ac691-bbbb-5cff-a046-7b9b8f4b9c6e
-- title:
--   Vertex Map: full Simplex Of Facet positive Ray Data
-- statement:
--   The deviation-zero and positive-mean data of a positive-ray facet witness transfer together to
--   its full-simplex embedding.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1676-L1685
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffinePositiveRayBoundary.lean#L1676-L1685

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

theorem NRR.AffinePositiveRayBoundary.VertexMap.fullSimplexOfFacet_positiveRayData
    (hp : Nat.Prime p) (V : VertexMap p) (k : Fin (p + 1))
    (u : StandardSimplex (p - 1))
    (hdev : ∀ q : Fin (p - 1), deviation hp (facetAffineValue V k u) q = 0)
    (hmean : 0 < mean hp (facetAffineValue V k u)) :
    (∀ q : Fin (p - 1),
      deviation hp (affineValue V (fullSimplexOfFacet hp k u)) q = 0) ∧
      0 < mean hp (affineValue V (fullSimplexOfFacet hp k u)) := by sorry
