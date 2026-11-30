-- Prove2me | Theorems.hex_1d.hex_a1.Thm_SphereOddDegree_singularHomologyMap_eq_of_homotopic
-- name    : SphereOddDegree.singularHomologyMap_eq_of_homotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:04:41.927379+00:00
-- url     : https://prove2.me/theorems/1da1d2f2-081f-4788-8009-0686a00ca323
-- title:
--   Sphere Odd Degree: singular Homology Map eq of homotopic
-- statement:
--   **Conditional homotopy invariance (`Homotopic` form).**
--
--   Assuming the prism operator, homotopic `TopCat` maps `f, g : X ⟶ Y` (i.e.
--   `ContinuousMap.Homotopic f.hom g.hom`) induce equal maps on the `n`-th integral
--   singular homology.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvariance.lean#L51-L57
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvariance.lean#L51-L57

import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.singularHomologyMap_eq_of_homotopic
    (prism : SingularPrismOperator)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g := by sorry
