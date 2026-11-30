-- Prove2me | Theorems.hex_0d.hex_03.Thm_SphereOddDegree_cochainPow_fixed
-- name    : SphereOddDegree.cochainPow_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:18.545926+00:00
-- url     : https://prove2.me/theorems/0d03e053-9a7e-401c-9bef-0b9067ed7174
-- title:
--   Sphere Odd Degree: cochain Pow fixed
-- statement:
--   **Fixed-point powers at cochain level.** If a degree-one cochain `φ` is fixed
--   by the pullback `f^*` of a self-map `f : X ⟶ X` (i.e. `f^*φ = φ`), then so are all
--   its cup powers: `f^*(φⁿ) = φⁿ`. This is the cochain-level form of the final
--   target `fbar^*(α)=α ⟹ fbar^*(αⁿ)=αⁿ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L131-L134
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L131-L134

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.cochainPow_fixed {R : Type} [CommRing R] {X : TopCat.{0}} (f : X ⟶ X)
    (φ : singularCochainGroup R X 1) (hφ : cochainPullback f 1 φ = φ) (n : ℕ) :
    cochainPullback f n (cochainPow φ n) = cochainPow φ n := by sorry
