-- Prove2me | Theorems.hex_0f.hex_4f.Thm_SphereOddDegree_AffineBarycentricSubdivision_coneSimplex_face_one_zero
-- name    : SphereOddDegree.AffineBarycentricSubdivision.coneSimplex_face_one_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:39:49.537045+00:00
-- url     : https://prove2.me/theorems/0f4f8ee0-96fe-5cb6-9ff0-ebc8b5815f81
-- title:
--   Affine Barycentric Subdivision: cone Simplex face one zero
-- statement:
--   The Affine Barycentric Subdivision construction uses the cone Simplex face one zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L335-L356
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L335-L356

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

theorem SphereOddDegree.AffineBarycentricSubdivision.coneSimplex_face_one_zero (n : ℕ) (v : Delta n)
    (σ : singularSimplices (TopCat.of (Delta n)) 0) :
    AlexanderWhitney.faceSimplex (TopCat.of (Delta n)) 0 1 (coneSimplex n 0 v σ)
      = constSimplex0 n v := by sorry
