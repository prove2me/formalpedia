-- Prove2me | Theorems.hex_26.hex_92.Thm_SphereOddDegree_cochainPullback_eval
-- name    : SphereOddDegree.cochainPullback_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:43:12.263943+00:00
-- url     : https://prove2.me/theorems/2692b77f-b977-4262-a5c6-37c39a487604
-- title:
--   Sphere Odd Degree: cochain Pullback eval
-- statement:
--   **Pullback evaluation.** `(f^* φ)(τ) = φ(f ∘ τ)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L201-L210
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L201-L210

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.cochainPullback_eval {R : Type} [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (p : ℕ) (φ : singularCochainGroup R Y p) (τ : singularSimplices X p) :
    cochainEval p (cochainPullback f p φ) τ
      = cochainEval p φ ((TopCat.toSSet.map f).app (Opposite.op (SimplexCategory.mk p)) τ) := by sorry
