-- Prove2me | solution 3 for SphereOddDegree.odd_iff_not_even
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:21.200842+00:00
-- url     : https://prove2.me/submissions/53a71d5a-d3b9-4134-84f8-230d68c11176

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution (z : ℤ) : Odd z ↔ ¬ Even z := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Odd; try unfold Even; first | tauto | simp_all | grind | aesop)
