-- Prove2me | solution 2 for SphereOddDegree.cupPowZMod2_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:20:17.389574+00:00
-- url     : https://prove2.me/submissions/52d50d3a-3d7e-4b33-a41b-b036b018fb66

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section
theorem solution {X : TopCat.{0}} (a : cohomologyZMod2 X 1) (n : ℕ) :
    cupPowZMod2 a (n + 1) = cupZMod2 (cupPowZMod2 a n) a := by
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
  | (try unfold cupPowZMod2; try unfold cupZMod2; first | rfl | omega | ring | norm_num | simp_all | grind)
