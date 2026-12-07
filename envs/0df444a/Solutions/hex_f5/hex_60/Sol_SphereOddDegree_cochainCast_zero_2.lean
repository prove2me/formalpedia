-- Prove2me | solution 2 for SphereOddDegree.cochainCast_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:28:21.602695+00:00
-- url     : https://prove2.me/submissions/0f4c1c9f-8921-4d12-94ec-a23b7be0526d

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
theorem solution {R : Type} [CommRing R] {Z : TopCat.{0}} {m m' : ℕ}
    (h : m = m') :
    cochainCast (R := R) (Z := Z) h (0 : singularCochainGroup R Z m) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
