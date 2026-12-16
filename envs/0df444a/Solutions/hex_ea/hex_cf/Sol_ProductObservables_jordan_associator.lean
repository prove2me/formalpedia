-- Prove2me | solution 1 for ProductObservables.jordan_associator
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:21:00.411939+00:00
-- url     : https://prove2.me/submissions/e04d306a-432d-47db-ac23-6dbadb3a4fdf

import Mathlib
import Definitions.hex_c3.hex_23.Def_ProductObservables_Defs
namespace ProductObservables
variable {n : Type} [Fintype n] [DecidableEq n]
theorem _root_.solution (A B C : Matrix n n ℂ) :
    jordanProduct (jordanProduct A B) C - jordanProduct A (jordanProduct B C) =
      (1 / 4 : ℂ) • commutator B (commutator A C) := by
  unfold jordanProduct commutator
  simp only [smul_add, smul_sub, mul_add, add_mul, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  module
end ProductObservables
