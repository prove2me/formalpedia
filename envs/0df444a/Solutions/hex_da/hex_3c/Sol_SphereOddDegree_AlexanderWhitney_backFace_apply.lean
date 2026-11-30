-- Prove2me | solution 1 for SphereOddDegree.AlexanderWhitney.backFace_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:05:54.776776+00:00
-- url     : https://prove2.me/submissions/36056893-ea40-4a46-bde5-36918521959f

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution (p q : ℕ) (i : Fin (q + 1)) :
    ((backFace p q).toOrderHom i : ℕ) = i.val + p := rfl
end SphereOddDegree.AlexanderWhitney
