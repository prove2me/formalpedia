-- Prove2me | Theorems.hex_20.hex_59.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_dist_vertex_step_le
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.dist_vertex_step_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:38:21.8698+00:00
-- url     : https://prove2.me/theorems/2059fce7-d1e3-5678-95af-239d166ad0a5
-- title:
--   Barycentric Subdivision Diameter: dist vertex step le
-- statement:
--   The Barycentric Subdivision Diameter construction uses the dist vertex step le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L91-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L91-L119

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SphereOddDegree.BarycentricSubdivisionDiameter.dist_vertex_step_le (n : ℕ) (V : Fin (n + 1) → E)
    (π : Equiv.Perm (Fin (n + 1))) (l i : Fin (n + 1)) (hi : i ≤ l) :
    dist (V (π i)) (stepVertices n V π l)
      ≤ (l.val : ℝ) / (l.val + 1) * Metric.diam (Set.range V) := by sorry
