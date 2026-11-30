-- Prove2me | Theorems.hex_00.hex_df.Thm_SphereOddDegree_singularHomologyMap_eq_of_homotopy
-- name    : SphereOddDegree.singularHomologyMap_eq_of_homotopy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:04:49.122077+00:00
-- url     : https://prove2.me/theorems/00dfc182-891c-41b6-9345-b9fe5b910ad5
-- title:
--   Sphere Odd Degree: singular Homology Map eq of homotopy
-- statement:
--   **Conditional homotopy invariance (topological homotopy form).**
--
--   Assuming the prism operator, a topological homotopy between two `TopCat` maps
--   `f, g : X ⟶ Y` induces equal maps on the `n`-th integral singular homology.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvariance.lean#L38-L44
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvariance.lean#L38-L44

import Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.singularHomologyMap_eq_of_homotopy
    (prism : SingularPrismOperator)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g := by sorry
