-- Prove2me | solution 1 for SphereOddDegree.cochainEval_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:32:24.097233+00:00
-- url     : https://prove2.me/submissions/aac9f39c-940a-4c2c-b0e6-1bf5239f519b

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (s : R) (φ : singularCochainGroup R Z p) (τ : singularSimplices Z p) :
    cochainEval p (s • φ) τ = s * cochainEval p φ τ := rfl
end SphereOddDegree
