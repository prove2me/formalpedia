-- Prove2me | Theorems.hex_41.hex_57.Thm_SphereOddDegree_singularCohomologyFunctor_map_comp
-- name    : SphereOddDegree.singularCohomologyFunctor_map_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:57:47.099301+00:00
-- url     : https://prove2.me/theorems/4157c3d9-79c4-489b-8145-cc56e99ddc39
-- title:
--   Sphere Odd Degree: singular Cohomology Functor map comp
-- statement:
--   Functoriality: the singular cohomology functor preserves composition. Note
--   that, being contravariant in the space, this reverses the order of the induced
--   pullbacks at the level of `TopCat`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomology.lean#L114-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomology.lean#L114-L119

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.singularCohomologyFunctor_map_comp (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) {X Y Z : TopCat.{0}ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (singularCohomologyFunctor R M n).map (f ≫ g)
      = (singularCohomologyFunctor R M n).map f
          ≫ (singularCohomologyFunctor R M n).map g := by sorry
