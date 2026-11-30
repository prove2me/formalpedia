-- Prove2me | Theorems.hex_3f.hex_b4.Thm_SphereOddDegree_cochainCup_add_left
-- name    : SphereOddDegree.cochainCup_add_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:45.842357+00:00
-- url     : https://prove2.me/theorems/3fb4c2c6-fb14-4512-aa3e-9d1d59d13507
-- title:
--   Sphere Odd Degree: cochain Cup add left
-- statement:
--   The cup product is additive in its left argument.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L139-L144
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L139-L144

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCup_add_left {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (φ φ' : singularCochainGroup R Z p) (ψ : singularCochainGroup R Z q) :
    cochainCup p q (φ + φ') ψ = cochainCup p q φ ψ + cochainCup p q φ' ψ := by sorry
