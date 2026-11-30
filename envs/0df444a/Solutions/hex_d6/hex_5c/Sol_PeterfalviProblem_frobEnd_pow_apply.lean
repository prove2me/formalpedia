-- Prove2me | solution 1 for PeterfalviProblem.frobEnd_pow_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:45:23.779572+00:00
-- url     : https://prove2.me/submissions/d9404b09-80e7-4fe6-beb3-62d0c992f769

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Theorems.hex_9d.hex_99.Thm_PeterfalviProblem_frobEnd_apply

set_option autoImplicit false
open PeterfalviProblem
open Polynomial
variable (p q : ℕ) [Fact p.Prime]
namespace PeterfalviProblem
theorem _root_.solution (j : ℕ) (y : GaloisField p q) :
    (frobEnd p q ^ j) y = y ^ p ^ j := by
  induction j with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, frobEnd_apply, ← pow_mul, ← pow_succ]
end PeterfalviProblem
