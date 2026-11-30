-- Prove2me | Theorems.hex_18.hex_37.Thm_SphereOddDegree_cochainPow_naturality
-- name    : SphereOddDegree.cochainPow_naturality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:51:28.742209+00:00
-- url     : https://prove2.me/theorems/183794c0-fae5-582f-ac74-aca3797ffa10
-- title:
--   Sphere Odd Degree: cochain Pow naturality
-- statement:
--   **Naturality of powers (cochain level).** `f^*(φ^n) = (f^* φ)^n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L280-L288
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L280-L288

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainPow_naturality {R : Type} [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (φ : singularCochainGroup R Y 1) (n : ℕ) :
    cochainPullback f n (cochainPow φ n) = cochainPow (cochainPullback f 1 φ) n := by sorry
