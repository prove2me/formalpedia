-- Prove2me | Theorems.hex_10.hex_b0.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_exists_iteratedSubdivision_affine_diameter_lt
-- name    : SphereOddDegree.BarycentricSubdivisionDiameter.exists_iteratedSubdivision_affine_diameter_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:49:53.792604+00:00
-- url     : https://prove2.me/theorems/10b0a844-353a-59ba-977f-893ac4d15637
-- title:
--   Barycentric Subdivision Diameter: exists iterated Subdivision affine diameter lt
-- statement:
--   The Barycentric Subdivision Diameter construction uses the exists iterated Subdivision affine diameter lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L222-L227
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionDiameter.lean#L222-L227

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter

theorem SphereOddDegree.BarycentricSubdivisionDiameter.exists_iteratedSubdivision_affine_diameter_lt (n : ℕ) (eps : ℝ)
    (heps : 0 < eps) :
    ∃ N : ℕ, ∀ (πs : Fin N → Equiv.Perm (Fin (n + 1))),
      Metric.diam (Set.range (iterVertices n N πs (stdVerts n))) < eps := by sorry
