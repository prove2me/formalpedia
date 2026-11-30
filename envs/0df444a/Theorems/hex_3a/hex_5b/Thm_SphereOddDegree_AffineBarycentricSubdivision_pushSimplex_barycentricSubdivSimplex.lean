-- Prove2me | Theorems.hex_3a.hex_5b.Thm_SphereOddDegree_AffineBarycentricSubdivision_pushSimplex_barycentricSubdivSimplex
-- name    : SphereOddDegree.AffineBarycentricSubdivision.pushSimplex_barycentricSubdivSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:09:16.032155+00:00
-- url     : https://prove2.me/theorems/3a5be90b-8fb9-50d5-bea7-c770c7eeb752
-- title:
--   Affine Barycentric Subdivision: push Simplex barycentric Subdiv Simplex
-- statement:
--   The Affine Barycentric Subdivision construction uses the push Simplex barycentric Subdiv Simplex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L88-L95
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L88-L95

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.pushSimplex_barycentricSubdivSimplex {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (σ : singularSimplices X n) :
    pushSimplex f n (barycentricSubdivSimplex X n π σ)
      = barycentricSubdivSimplex Y n π (pushSimplex f n σ) := by sorry
