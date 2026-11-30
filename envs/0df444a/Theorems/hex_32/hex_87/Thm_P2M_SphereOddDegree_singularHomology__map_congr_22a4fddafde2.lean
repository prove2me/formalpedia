-- Prove2me | Theorems.hex_32.hex_87.Thm_P2M_SphereOddDegree_singularHomology__map_congr_22a4fddafde2
-- name    : P2M_SphereOddDegree_singularHomology__map_congr_22a4fddafde2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:23:47.738975+00:00
-- url     : https://prove2.me/theorems/3287d001-562f-404c-8e9f-b6f524473603
-- title:
--   P2 M Sphere Odd Degree singular Homology  map congr 22a4fddafde2: P2 M Sphere Odd Degree singular Homology  map congr 22a4fddafde2
-- statement:
--   Congruence: equal `TopCat` morphisms induce equal maps on integral singular
--   homology.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyFunctorAPI.lean#L59-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyFunctorAPI.lean#L59-L62

import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem P2M_SphereOddDegree_singularHomology__map_congr_22a4fddafde2 {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : f = g) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g := by sorry

alias «SphereOddDegree».«singularHomologyℤ_map_congr» := P2M_SphereOddDegree_singularHomology__map_congr_22a4fddafde2
