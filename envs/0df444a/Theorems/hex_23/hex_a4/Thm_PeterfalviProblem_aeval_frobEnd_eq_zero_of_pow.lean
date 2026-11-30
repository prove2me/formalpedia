-- Prove2me | Theorems.hex_23.hex_a4.Thm_PeterfalviProblem_aeval_frobEnd_eq_zero_of_pow
-- name    : PeterfalviProblem.aeval_frobEnd_eq_zero_of_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:57.583864+00:00
-- url     : https://prove2.me/theorems/23a409dd-f4c2-4587-a07b-1c2becd13008
-- title:
--   Peterfalvi Problem: aeval frob End eq zero of pow
-- statement:
--   If `p ∤ q` and `cⁿ` kills `S`, then `c` kills `S`. Here we use that `X^q - 1` has no repeated
--   factors when `p ∤ q`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L210-L241
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L210-L241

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

theorem PeterfalviProblem.aeval_frobEnd_eq_zero_of_pow (hq0 : q ≠ 0) (hpq : ¬ p ∣ q)
    {S : GaloisField p q} {c : (ZMod p)[X]} {n : ℕ} (hn : n ≠ 0)
    (h : aeval (frobEnd p q) (c ^ n) S = 0) : aeval (frobEnd p q) c S = 0 := by sorry
