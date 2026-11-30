-- Prove2me | Theorems.hex_37.hex_57.Thm_P2M_SphereOddDegree_singularHomology__map_comp_83d1e7a52a0b
-- name    : P2M_SphereOddDegree_singularHomology__map_comp_83d1e7a52a0b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:22:40.62903+00:00
-- url     : https://prove2.me/theorems/37579bdb-9ba1-5a05-9745-96a30b7a4df7
-- title:
--   P2 M Sphere Odd Degree singular Homology  map comp 83d1e7a52a0b: P2 M Sphere Odd Degree singular Homology  map comp 83d1e7a52a0b
-- statement:
--   Functoriality: the integral singular homology functor preserves composition.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyFunctorAPI.lean#L51-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyFunctorAPI.lean#L51-L55

import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem P2M_SphereOddDegree_singularHomology__map_comp_83d1e7a52a0b {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (singularHomologyℤ n).map (f ≫ g)
      = (singularHomologyℤ n).map f ≫ (singularHomologyℤ n).map g := by sorry

alias «SphereOddDegree».«singularHomologyℤ_map_comp» := P2M_SphereOddDegree_singularHomology__map_comp_83d1e7a52a0b
