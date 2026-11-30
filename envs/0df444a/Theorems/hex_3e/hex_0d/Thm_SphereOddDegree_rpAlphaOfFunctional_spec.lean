-- Prove2me | Theorems.hex_3e.hex_0d.Thm_SphereOddDegree_rpAlphaOfFunctional_spec
-- name    : SphereOddDegree.rpAlphaOfFunctional_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:02:52.211685+00:00
-- url     : https://prove2.me/theorems/3e0d8ac6-bc01-5609-96c6-be115e0d808c
-- title:
--   Sphere Odd Degree: rp Alpha Of Functional spec
-- statement:
--   Defining property: the Kronecker functional of `rpAlphaOfFunctional n g` is
--   exactly `g`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ConstructRPAlpha.lean#L30-L33
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ConstructRPAlpha.lean#L30-L33

import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.rpAlphaOfFunctional_spec (n : ℕ)
    (g : homologyZMod2 (TopCat.of (RP n)) 1 →ₗ[ZMod 2] ZMod 2) :
    (kroneckerMap (TopCat.of (RP n)) 1).hom (rpAlphaOfFunctional n g) = g := by sorry
