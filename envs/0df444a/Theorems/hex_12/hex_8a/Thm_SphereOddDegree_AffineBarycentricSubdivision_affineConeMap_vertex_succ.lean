-- Prove2me | Theorems.hex_12.hex_8a.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineConeMap_vertex_succ
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineConeMap_vertex_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:16:32.481542+00:00
-- url     : https://prove2.me/theorems/128afaeb-0302-5170-8519-b2b107d09dae
-- title:
--   Affine Barycentric Subdivision: affine Cone Map vertex succ
-- statement:
--   The Affine Barycentric Subdivision construction uses the affine Cone Map vertex succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L77-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L77-L99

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

theorem SphereOddDegree.AffineBarycentricSubdivision.affineConeMap_vertex_succ {n k : ℕ} (v : Delta n) (τ : Delta k → Delta n)
    (i : Fin (k + 1)) :
    affineConeMap v τ (stdSimplex.vertex i.succ) = τ (stdSimplex.vertex i) := by sorry
