-- Prove2me | Theorems.hex_30.hex_1a.Thm_SphereOddDegree_AlexanderWhitney_frontSimplex_naturality
-- name    : SphereOddDegree.AlexanderWhitney.frontSimplex_naturality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:14:15.908294+00:00
-- url     : https://prove2.me/theorems/301abe27-d1f9-4d55-af07-980ba27ec8cf
-- title:
--   Alexander Whitney: front Simplex naturality
-- statement:
--   **Naturality of the front face in the space.** A continuous map `f : X ⟶ Y`
--   commutes with taking front faces of singular simplices. This is naturality of the
--   singular simplicial set functor `TopCat.toSSet`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L191-L197
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean#L191-L197

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney

theorem SphereOddDegree.AlexanderWhitney.frontSimplex_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q⦌ : SimplexCategory))) :
    (TopCat.toSSet.map f).app (Opposite.op (⦋p⦌ : SimplexCategory)) (frontSimplex X p q σ)
      = frontSimplex Y p q
          ((TopCat.toSSet.map f).app (Opposite.op (⦋p + q⦌ : SimplexCategory)) σ) := by sorry
