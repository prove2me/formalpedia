-- Prove2me | Theorems.hex_30.hex_58.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_diam_le
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_diam_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:48:28.200142+00:00
-- url     : https://prove2.me/theorems/30587754-e5a5-4d99-801f-bf091453a414
-- title:
--   Barycentric Subdivision Diameter: iter Vertices diam le
-- statement:
--   The Barycentric Subdivision Diameter construction uses the iter Vertices diam le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L183-L194
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L183-L194

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_diam_le (n N : ℕ)
    (πs : Fin N → Equiv.Perm (Fin (n + 1))) (V : Fin (n + 1) → E) :
    Metric.diam (Set.range (iterVertices n N πs V))
      ≤ (contractionFactor n) ^ N * Metric.diam (Set.range V) := by sorry
