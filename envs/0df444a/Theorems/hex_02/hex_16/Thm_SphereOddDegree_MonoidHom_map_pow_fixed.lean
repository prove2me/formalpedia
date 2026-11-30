-- Prove2me | Theorems.hex_02.hex_16.Thm_SphereOddDegree_MonoidHom_map_pow_fixed
-- name    : SphereOddDegree.MonoidHom.map_pow_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:14.05243+00:00
-- url     : https://prove2.me/theorems/02165595-3fe3-5912-b0af-e9514718080a
-- title:
--   Monoid Hom: map pow fixed
-- statement:
--   A monoid homomorphism fixes the powers of any fixed point: `φ a = a ⟹
--   φ(aⁿ) = aⁿ`. This is the algebraic shape of the final target
--   `fbar^*(α)=α ⟹ fbar^*(αⁿ)=αⁿ` once the pullback is a (multiplicative) ring map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L35-L36
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L35-L36

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.MonoidHom.map_pow_fixed {M : Type*} [Monoid M] (φ : M →* M) {a : M}
    (ha : φ a = a) (n : ℕ) : φ (a ^ n) = a ^ n := by sorry
