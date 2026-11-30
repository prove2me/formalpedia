-- Prove2me | Theorems.hex_23.hex_40.Thm_SphereOddDegree_chainmap_generator
-- name    : SphereOddDegree.chainmap_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:49:28.323877+00:00
-- url     : https://prove2.me/theorems/2340fdc0-5834-4270-af4f-512641525345
-- title:
--   Sphere Odd Degree: chainmap generator
-- statement:
--   The singular chain map sends the generator at a simplex `τ` to the generator at
--   its pushforward `f ∘ τ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L192-L198
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean#L192-L198

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree

theorem SphereOddDegree.chainmap_generator {R : Type} [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)
    (n : ℕ) (τ : singularSimplices X n) :
    (Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R) τ)
      ≫ ((((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f).f n)
      = Sigma.ι (fun (_ : singularSimplices Y n) => ModuleCat.of R R)
          ((TopCat.toSSet.map f).app (Opposite.op (SimplexCategory.mk n)) τ) := by sorry
