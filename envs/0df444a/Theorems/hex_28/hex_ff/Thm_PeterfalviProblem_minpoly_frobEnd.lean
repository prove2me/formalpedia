-- Prove2me | Theorems.hex_28.hex_ff.Thm_PeterfalviProblem_minpoly_frobEnd
-- name    : PeterfalviProblem.minpoly_frobEnd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:30:44.804471+00:00
-- url     : https://prove2.me/theorems/28ff6ec6-c0ce-5159-9cd3-0386e421ae74
-- title:
--   Peterfalvi Problem: minpoly frob End
-- statement:
--   The minimal polynomial of the Frobenius map is `X^q - 1`. This is Mathlib's
--   `FiniteField.minpoly_frobeniusAlgHom`, which uses the linear independence of the field
--   automorphisms.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L52-L55
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L52-L55

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
set_option autoImplicit false
open PeterfalviProblem
open Polynomial
variable (p q : ℕ) [Fact p.Prime]

theorem PeterfalviProblem.minpoly_frobEnd (hq0 : q ≠ 0) :
    minpoly (ZMod p) (frobEnd p q) = X ^ q - 1 := by sorry
