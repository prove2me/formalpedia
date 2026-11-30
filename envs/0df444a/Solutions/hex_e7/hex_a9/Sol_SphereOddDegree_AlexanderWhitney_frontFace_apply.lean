-- Prove2me | solution 1 for SphereOddDegree.AlexanderWhitney.frontFace_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:06:45.202692+00:00
-- url     : https://prove2.me/submissions/99aa8390-2314-4087-9f22-6a0da080f778

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution (p q : ℕ) (i : Fin (p + 1)) :
    ((frontFace p q).toOrderHom i : ℕ) = i.val := rfl
end SphereOddDegree.AlexanderWhitney
