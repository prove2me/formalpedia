-- Prove2me | Theorems.hex_36.hex_92.Thm_SphereOddDegree_AlexanderWhitney_awPair_naturality
-- name    : SphereOddDegree.AlexanderWhitney.awPair_naturality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:43.765826+00:00
-- url     : https://prove2.me/theorems/36923d29-03a4-5360-ab55-8cac7000cbb2
-- title:
--   Alexander Whitney: aw Pair naturality
-- statement:
--   **Naturality of the object-level AW diagonal component in the space.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L291-L298
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L291-L298

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.awPair_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q⦌ : SimplexCategory))) :
    awPair Y p q ((TopCat.toSSet.map f).app (Opposite.op (⦋p + q⦌ : SimplexCategory)) σ)
      = (((TopCat.toSSet.map f).app (Opposite.op (⦋p⦌ : SimplexCategory))) (awPair X p q σ).1,
         ((TopCat.toSSet.map f).app (Opposite.op (⦋q⦌ : SimplexCategory))) (awPair X p q σ).2) := by sorry
