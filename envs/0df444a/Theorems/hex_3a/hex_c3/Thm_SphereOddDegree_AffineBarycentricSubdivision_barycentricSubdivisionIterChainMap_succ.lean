-- Prove2me | Theorems.hex_3a.hex_c3.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterChainMap_succ
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterChainMap_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:46.48718+00:00
-- url     : https://prove2.me/theorems/3ac3165a-04e0-559d-83f6-7a65b22f577e
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Iter Chain Map succ
-- statement:
--   The Affine Barycentric Subdivision construction uses the barycentric Subdivision Iter Chain Map succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L25-L28
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L25-L28

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterChainMap_succ
    (R : Type) [CommRing R] (X : TopCat.{0}) (N : ℕ) :
    barycentricSubdivisionIterChainMap R X (N+1)
      = barycentricSubdivisionChainMap R X ≫ barycentricSubdivisionIterChainMap R X N := by sorry
