-- Prove2me | solution 1 for PeterfalviProblem.aeval_frobEnd_self_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:44:31.503027+00:00
-- url     : https://prove2.me/submissions/a5927a85-ccb8-4f85-bf89-67c268d9eb84

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Theorems.hex_28.hex_ff.Thm_PeterfalviProblem_minpoly_frobEnd

set_option autoImplicit false
open PeterfalviProblem
open Polynomial
variable (p q : ℕ) [Fact p.Prime]
namespace PeterfalviProblem
theorem _root_.solution (hq0 : q ≠ 0) (y : GaloisField p q) :
    aeval (frobEnd p q) (X ^ q - 1 : (ZMod p)[X]) y = 0 := by
  have h := minpoly.aeval (ZMod p) (frobEnd p q)
  rw [minpoly_frobEnd p q hq0] at h
  rw [h]
  rfl
end PeterfalviProblem
