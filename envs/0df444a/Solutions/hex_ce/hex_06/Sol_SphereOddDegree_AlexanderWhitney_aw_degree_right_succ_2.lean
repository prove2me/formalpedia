-- Prove2me | solution 2 for SphereOddDegree.AlexanderWhitney.aw_degree_right_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:34.99559+00:00
-- url     : https://prove2.me/submissions/052d3ca8-3cb5-4173-b844-8ceedd8cd1a9

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
theorem solution (p q : ℕ) : p + (q + 1) = p + q + 1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
