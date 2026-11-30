-- Prove2me | Theorems.hex_09.hex_29.Thm_SphereOddDegree_singularHomologyFunctor_map_eq_of_homotopic
-- name    : SphereOddDegree.singularHomologyFunctor_map_eq_of_homotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:56:31.814051+00:00
-- url     : https://prove2.me/theorems/092945bb-c5da-4426-98c6-1a208dbde5ef
-- title:
--   Sphere Odd Degree: singular Homology Functor map eq of homotopic
-- statement:
--   **Conditional homotopy invariance (raw functor form).**
--
--   The same statement as `singularHomologyMap_eq_of_homotopic`, written directly in
--   terms of `AlgebraicTopology.singularHomologyFunctor`, for callers that prefer the
--   unfolded functor.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvariance.lean#L77-L83
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvariance.lean#L77-L83

import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.singularHomologyFunctor_map_eq_of_homotopic
    (prism : SingularPrismOperator)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f
      = ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map g := by sorry
