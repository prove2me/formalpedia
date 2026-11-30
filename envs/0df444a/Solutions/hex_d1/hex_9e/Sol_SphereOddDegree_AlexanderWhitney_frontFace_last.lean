-- Prove2me | solution 1 for SphereOddDegree.AlexanderWhitney.frontFace_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:41.721967+00:00
-- url     : https://prove2.me/submissions/3d8a9970-cfcd-4531-92de-ffc5e61cb986

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution (p q : ℕ) : ((frontFace p q).toOrderHom (Fin.last p) : ℕ) = p := rfl
end SphereOddDegree.AlexanderWhitney
