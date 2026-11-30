-- Prove2me | Theorems.hex_41.hex_c9.Thm_SphereOddDegree_cochainCup_smul_right
-- name    : SphereOddDegree.cochainCup_smul_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:32.580107+00:00
-- url     : https://prove2.me/theorems/41c92191-d5c1-49c2-ab2c-d05a0a8aa265
-- title:
--   Sphere Odd Degree: cochain Cup smul right
-- statement:
--   The cup product is `R`-linear in its right argument.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L163-L168
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L163-L168

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainCup_smul_right {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (s : R) (φ : singularCochainGroup R Z p) (ψ : singularCochainGroup R Z q) :
    cochainCup p q φ (s • ψ) = s • cochainCup p q φ ψ := by sorry
