-- Prove2me | solution 1 for SphereOddDegree.neg_one_pow_zmod2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:41:55.240146+00:00
-- url     : https://prove2.me/submissions/4d8c7bff-3f71-43c5-a8d9-7c9ddc231e3d

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (k : ℕ) : (-1 : ZMod 2) ^ k = 1 := by
  have : (-1 : ZMod 2) = 1 := by decide
  rw [this, one_pow]
end SphereOddDegree
