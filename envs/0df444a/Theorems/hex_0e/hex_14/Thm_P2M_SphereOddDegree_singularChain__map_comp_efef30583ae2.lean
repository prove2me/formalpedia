-- Prove2me | Theorems.hex_0e.hex_14.Thm_P2M_SphereOddDegree_singularChain__map_comp_efef30583ae2
-- name    : P2M_SphereOddDegree_singularChain__map_comp_efef30583ae2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:23:58.909075+00:00
-- url     : https://prove2.me/theorems/0e14b719-8b78-421d-ae97-022f9908e8b8
-- title:
--   P2 M Sphere Odd Degree singular Chain  map comp efef30583ae2: P2 M Sphere Odd Degree singular Chain  map comp efef30583ae2
-- statement:
--   Functoriality: the integral singular chain complex functor preserves
--   composition.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyFunctorAPI.lean#L73-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularHomologyFunctorAPI.lean#L73-L76

import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem P2M_SphereOddDegree_singularChain__map_comp_efef30583ae2 {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularChainℤ.map (f ≫ g) = singularChainℤ.map f ≫ singularChainℤ.map g := by sorry

alias «SphereOddDegree».«singularChainℤ_map_comp» := P2M_SphereOddDegree_singularChain__map_comp_efef30583ae2
