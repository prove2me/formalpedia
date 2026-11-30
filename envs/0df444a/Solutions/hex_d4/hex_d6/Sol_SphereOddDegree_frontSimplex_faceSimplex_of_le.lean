-- Prove2me | solution 1 for SphereOddDegree.frontSimplex_faceSimplex_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:40:24.878419+00:00
-- url     : https://prove2.me/submissions/b2a7a76a-fe02-44c3-9586-6dde1a556147

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Theorems.hex_d1.hex_06.Thm_P2M_SphereOddDegree_AlexanderWhitney_frontFace_comp___of_le_c8abf0b2eb37


set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (p q : ℕ) (k : Fin (p + q + 2))
    (hk : k.val ≤ p)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    frontSimplex X p q (faceSimplex X (p + q) k σ)
      = faceSimplex X p ⟨k.val, by omega⟩ (frontSimplex X (p + 1) q (awCastSimplex X p q σ)) := by
  unfold frontSimplex faceSimplex awCastSimplex
  rw [← Functor.map_comp_apply, ← op_comp, frontFace_comp_δ_of_le p q k hk]
  rw [op_comp, Functor.map_comp_apply, op_comp, Functor.map_comp_apply]
end SphereOddDegree
