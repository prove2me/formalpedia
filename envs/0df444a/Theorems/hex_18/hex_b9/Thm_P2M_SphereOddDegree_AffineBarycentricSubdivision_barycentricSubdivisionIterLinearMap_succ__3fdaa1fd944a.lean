-- Prove2me | Theorems.hex_18.hex_b9.Thm_P2M_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_succ__3fdaa1fd944a
-- name    : P2M_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_succ__3fdaa1fd944a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:19.795164+00:00
-- url     : https://prove2.me/theorems/18b933c3-fcd1-58ef-b394-51c499f80106
-- title:
--   P2 M Sphere Odd Degree Affine Barycentric Subdivision barycentric Subdivision Iter Linear Map succ  3fdaa1fd944a: P2 M Sphere Odd Degree Affine Barycentric Subdivision barycentric Subdivision Iter Lin
-- statement:
--   The P2 M Sphere Odd Degree Affine Barycentric Subdivision barycentric Subdivision Iter Linear Map succ  3fdaa1fd944a construction uses the P2 M Sphere Odd Degree Affine Barycentric Subdivision barycentric Subdivision Iter Linear Map succ  3fdaa1fd944a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallSimplex.lean#L213-L223
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallSimplex.lean#L213-L223

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_71.hex_b9.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
import Mathlib
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
open scoped BigOperators
open CategoryTheory AlgebraicTopology Finset
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}

theorem P2M_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_succ__3fdaa1fd944a (R : Type) [CommRing R] (X : TopCat.{0})
    (N n : ℕ) (c : singularChainGroup R X n) :
    barycentricSubdivisionIterLinearMap R X (N + 1) n c
      = (barycentricSubdivisionLinearMap R X n).hom
          (barycentricSubdivisionIterLinearMap R X N n c) := by sorry

alias «SphereOddDegree».«AffineBarycentricSubdivision».«barycentricSubdivisionIterLinearMap_succ'» := P2M_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_succ__3fdaa1fd944a
