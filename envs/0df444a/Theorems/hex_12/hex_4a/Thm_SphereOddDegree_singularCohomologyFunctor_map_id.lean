-- Prove2me | Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
-- name    : SphereOddDegree.singularCohomologyFunctor_map_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:31:44.125638+00:00
-- url     : https://prove2.me/theorems/124ab63b-4124-40c6-b29c-4508b649989b
-- title:
--   Sphere Odd Degree: singular Cohomology Functor map id
-- statement:
--   Functoriality: the singular cohomology functor preserves identities.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomology.lean#L106-L109
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomology.lean#L106-L109

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.singularCohomologyFunctor_map_id (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) (X : TopCat.{0}ᵒᵖ) :
    (singularCohomologyFunctor R M n).map (𝟙 X) = 𝟙 _ := by sorry
