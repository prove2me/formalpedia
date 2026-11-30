-- Prove2me | Theorems.hex_1d.hex_8c.Thm_SphereOddDegree_AffineBarycentricSubdivision_constSimplex0_continuousMap
-- name    : SphereOddDegree.AffineBarycentricSubdivision.constSimplex0_continuousMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:26:32.362847+00:00
-- url     : https://prove2.me/theorems/1d8c308f-ec03-581a-9c1c-5f3f8487dbae
-- title:
--   Affine Barycentric Subdivision: const Simplex0 continuous Map
-- statement:
--   The Affine Barycentric Subdivision construction uses the const Simplex0 continuous Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L303-L307
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionCone.lean#L303-L307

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

theorem SphereOddDegree.AffineBarycentricSubdivision.constSimplex0_continuousMap (n : ℕ) (v : Delta n) :
    singularSimplexAsContinuousMap (TopCat.of (Delta n)) 0 (constSimplex0 n v)
      = ContinuousMap.const (Delta 0) v := by sorry
