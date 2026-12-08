-- Prove2me | solution 3 for SphereOddDegree.cochainCast_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:46:26.496248+00:00
-- url     : https://prove2.me/submissions/d0c89d4a-6db4-4460-b818-b556f3300f45

import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
set_option autoImplicit true
open CategoryTheory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
theorem solution {R : Type} [CommRing R] {Z : TopCat.{0}} {m m' : ℕ}
    (h : m = m') :
    cochainCast (R := R) (Z := Z) h (0 : singularCochainGroup R Z m) = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold singularCochainGroup; first | rfl | simp_all | ring | omega | grind | aesop)
