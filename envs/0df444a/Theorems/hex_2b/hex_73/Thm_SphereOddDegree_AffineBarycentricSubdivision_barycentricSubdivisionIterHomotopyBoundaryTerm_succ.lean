-- Prove2me | Theorems.hex_2b.hex_73.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyBoundaryTerm_succ
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyBoundaryTerm_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:52.688128+00:00
-- url     : https://prove2.me/theorems/2b738843-f6e6-4212-9e8a-1688c3b47be3
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Iter Homotopy Boundary Term succ
-- statement:
--   The Affine Barycentric Subdivision construction uses the barycentric Subdivision Iter Homotopy Boundary Term succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L99-L103
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L99-L103

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyBoundaryTerm_succ
    (R : Type) [CommRing R] (X : TopCat.{0}) (N m : ℕ) (c : singularChainGroup R X (m+1)) :
    barycentricSubdivisionIterHomotopyBoundaryTerm R X N (m+1) c
      = barycentricSubdivisionIterHomotopyLinearMap R X N m
          ((singularBoundary R X m).hom c) := by sorry
