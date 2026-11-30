-- Prove2me | Theorems.hex_3e.hex_ee.Thm_SphereOddDegree_singularCohomologyZMod2_map_eq_of_homotopic
-- name    : SphereOddDegree.singularCohomologyZMod2_map_eq_of_homotopic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:05.93006+00:00
-- url     : https://prove2.me/theorems/3eee7361-c9bd-5eb7-a7c1-91b7f5d46412
-- title:
--   Sphere Odd Degree: singular Cohomology ZMod2 map eq of homotopic
-- statement:
--   **`ZMod 2` homotopy invariance (`Homotopic` form), unconditional.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L143-L147
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularCohomologyHomotopyInvariance.lean#L143-L147

import Mathlib.Algebra.Homology.Opposite
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Definitions.hex_07.hex_bc.Def_NRR_OddSphereDegree_AlgebraicTopology_Backports_PrismSimplicialHomotopy
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
set_option autoImplicit true
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite Limits
open SphereOddDegree
universe u v w

theorem SphereOddDegree.singularCohomologyZMod2_map_eq_of_homotopic (n : ℕ)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) :
    (singularCohomologyZMod2 n).map f.op = (singularCohomologyZMod2 n).map g.op := by sorry
