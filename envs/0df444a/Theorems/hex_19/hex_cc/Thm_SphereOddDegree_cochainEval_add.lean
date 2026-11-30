-- Prove2me | Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
-- name    : SphereOddDegree.cochainEval_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:26:37.064356+00:00
-- url     : https://prove2.me/theorems/19cc9b77-e1ea-5992-9ba7-ff604ccffdc0
-- title:
--   Sphere Odd Degree: cochain Eval add
-- statement:
--   The Sphere Odd Degree construction uses the cochain Eval add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L95-L97
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L95-L97

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainEval_add {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (φ ψ : singularCochainGroup R Z p) (τ : singularSimplices Z p) :
    cochainEval p (φ + ψ) τ = cochainEval p φ τ + cochainEval p ψ τ := by sorry

attribute [defeq] SphereOddDegree.cochainEval_add
