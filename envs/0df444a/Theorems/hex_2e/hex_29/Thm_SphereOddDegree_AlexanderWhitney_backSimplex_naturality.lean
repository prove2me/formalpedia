-- Prove2me | Theorems.hex_2e.hex_29.Thm_SphereOddDegree_AlexanderWhitney_backSimplex_naturality
-- name    : SphereOddDegree.AlexanderWhitney.backSimplex_naturality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:14:28.084975+00:00
-- url     : https://prove2.me/theorems/2e29964a-a5bc-4fbe-90b8-3c9b43b25d51
-- title:
--   Alexander Whitney: back Simplex naturality
-- statement:
--   **Naturality of the back face in the space.** A continuous map `f : X ⟶ Y`
--   commutes with taking back faces of singular simplices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L201-L207
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L201-L207

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.backSimplex_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q⦌ : SimplexCategory))) :
    (TopCat.toSSet.map f).app (Opposite.op (⦋q⦌ : SimplexCategory)) (backSimplex X p q σ)
      = backSimplex Y p q
          ((TopCat.toSSet.map f).app (Opposite.op (⦋p + q⦌ : SimplexCategory)) σ) := by sorry
