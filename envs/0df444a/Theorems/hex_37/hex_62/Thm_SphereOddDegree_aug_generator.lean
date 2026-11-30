-- Prove2me | Theorems.hex_37.hex_62.Thm_SphereOddDegree_aug_generator
-- name    : SphereOddDegree.aug_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:18.333134+00:00
-- url     : https://prove2.me/theorems/3762d65d-be01-41bf-9bca-5ad4d4b5ccfa
-- title:
--   Sphere Odd Degree: aug generator
-- statement:
--   The Sphere Odd Degree construction uses the aug generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L88-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularH0.lean#L88-L94

import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Definitions.hex_59.hex_68.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularH0
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
variable {X : TopCat.{0}}

theorem SphereOddDegree.aug_generator (σ : singularSimplices X 0) :
    (aug X).hom (chainGenerator ℤ X 0 σ) = 1 := by sorry
