-- Prove2me | Theorems.hex_13.hex_5f.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_zero
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:47:43.507233+00:00
-- url     : https://prove2.me/theorems/135f9dd5-9083-5233-b221-bff11dbfa814
-- title:
--   Barycentric Subdivision Diameter: iter Vertices zero
-- statement:
--   The Barycentric Subdivision Diameter construction uses the iter Vertices zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L173-L175
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L173-L175

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_zero (n : ℕ)
    (πs : Fin 0 → Equiv.Perm (Fin (n + 1))) (V : Fin (n + 1) → E) :
    iterVertices n 0 πs V = V := by sorry

attribute [defeq] SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_zero
