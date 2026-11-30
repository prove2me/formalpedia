-- Prove2me | Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
-- name    : SphereOddDegree.cochainPow_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:51:46.659356+00:00
-- url     : https://prove2.me/theorems/0dce506c-0b78-5b50-9944-595521cfcc72
-- title:
--   Sphere Odd Degree: cochain Pow succ
-- statement:
--   The Sphere Odd Degree construction uses the cochain Pow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L275-L277
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L275-L277

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainPow_succ {R : Type} [CommRing R] {Z : TopCat.{0}}
    (φ : singularCochainGroup R Z 1) (n : ℕ) :
    cochainPow φ (n + 1) = cochainCup n 1 (cochainPow φ n) φ := by sorry

attribute [defeq] SphereOddDegree.cochainPow_succ
