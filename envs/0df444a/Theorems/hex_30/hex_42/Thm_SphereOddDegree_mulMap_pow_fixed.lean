-- Prove2me | Theorems.hex_30.hex_42.Thm_SphereOddDegree_mulMap_pow_fixed
-- name    : SphereOddDegree.mulMap_pow_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:11.074531+00:00
-- url     : https://prove2.me/theorems/30423f3b-90d9-5f69-bd8c-d6f20a5b7b18
-- title:
--   Sphere Odd Degree: mul Map pow fixed
-- statement:
--   A multiplicative, unital self-map of a monoid fixes the powers of any fixed
--   point: if `φ a = a` then `φ(aⁿ) = aⁿ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L27-L30
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L27-L30

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.mulMap_pow_fixed {M : Type*} [Monoid M] {φ : M → M}
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (hone : φ 1 = 1) {a : M}
    (ha : φ a = a) (n : ℕ) : φ (a ^ n) = a ^ n := by sorry
