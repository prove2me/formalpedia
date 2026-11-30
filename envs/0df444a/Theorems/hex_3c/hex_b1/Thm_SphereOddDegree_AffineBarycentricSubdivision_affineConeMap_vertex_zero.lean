-- Prove2me | Theorems.hex_3c.hex_b1.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineConeMap_vertex_zero
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineConeMap_vertex_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:16:11.221586+00:00
-- url     : https://prove2.me/theorems/3cb1b773-04a2-528d-935a-853ebf6c8c56
-- title:
--   Affine Barycentric Subdivision: affine Cone Map vertex zero
-- statement:
--   The Affine Barycentric Subdivision construction uses the affine Cone Map vertex zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L72-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L72-L75

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Mathlib
import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.affineConeMap_vertex_zero {n k : ℕ} (v : Delta n) (τ : Delta k → Delta n) :
    affineConeMap v τ (stdSimplex.vertex (0 : Fin (k + 1 + 1))) = v := by sorry
