-- Prove2me | Theorems.hex_27.hex_e0.Thm_SphereOddDegree_GradedCupPullback_pow_zero
-- name    : SphereOddDegree.GradedCupPullback.pow_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:27.475005+00:00
-- url     : https://prove2.me/theorems/27e0e52f-a269-4c78-bc64-366b84d08413
-- title:
--   Graded Cup Pullback: pow zero
-- statement:
--   The Graded Cup Pullback construction uses the pow zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L78-L78
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductPowers.lean#L78-L78

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.GradedCupPullback
variable {A : ℕ → Type*}

theorem SphereOddDegree.GradedCupPullback.pow_zero (G : GradedCupPullback A) (x : A 1) : G.pow x 0 = G.one := by sorry

attribute [defeq] SphereOddDegree.GradedCupPullback.pow_zero
