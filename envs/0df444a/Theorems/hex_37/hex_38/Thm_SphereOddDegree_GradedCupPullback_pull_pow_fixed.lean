-- Prove2me | Theorems.hex_37.hex_38.Thm_SphereOddDegree_GradedCupPullback_pull_pow_fixed
-- name    : SphereOddDegree.GradedCupPullback.pull_pow_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:38.246857+00:00
-- url     : https://prove2.me/theorems/3738f058-c917-4e44-a434-2cf6fddcf738
-- title:
--   Graded Cup Pullback: pull pow fixed
-- statement:
--   **Fixed-point powers.** If `pull x = x` then `pull(xⁿ) = xⁿ` for all `n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L90-L91
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L90-L91

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.GradedCupPullback
variable {A : ℕ → Type*}

theorem SphereOddDegree.GradedCupPullback.pull_pow_fixed (G : GradedCupPullback A) {x : A 1} (hx : G.pull x = x) (n : ℕ) :
    G.pull (G.pow x n) = G.pow x n := by sorry
