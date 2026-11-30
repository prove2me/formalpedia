-- Prove2me | solution 1 for OAI.SevenEighths.CubicSieve.energy_le_squaredNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T22:41:21.352248+00:00
-- url     : https://prove2.me/submissions/fb5cec14-37a5-464f-b0c0-a18ede3207ff

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_fe.Def_OAI_NumberTheory_DirichletL_CubicSieve_Operator
import Theorems.hex_c0.hex_cd.Thm_OAI_SevenEighths_CubicSieve_operator_apply
import Theorems.hex_54.hex_c1.Thm_OAI_SevenEighths_CubicSieve_conjugateVector_apply
import Theorems.hex_03.hex_e0.Thm_OAI_SevenEighths_CubicSieve_norm_conjugateVector
attribute [local simp] OAI.SevenEighths.CubicSieve.operator_apply
attribute [local simp] OAI.SevenEighths.CubicSieve.conjugateVector_apply
attribute [local simp] OAI.SevenEighths.CubicSieve.norm_conjugateVector

set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.CubicSieve
open scoped BigOperators
noncomputable section
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
omit [DecidableEq m]
namespace OAI.SevenEighths.CubicSieve
theorem _root_.solution (A : Matrix m n ℂ) (c : n → ℂ) :
    (∑ i, ‖∑ j, A i j * c j‖ ^ 2) ≤ squaredNorm A * ∑ j, ‖c j‖ ^ 2 := by
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 c
  have h := (operator A).le_opNorm x
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  simpa only [squaredNorm, mul_pow, EuclideanSpace.norm_sq_eq, operator_apply, x] using hs
end OAI.SevenEighths.CubicSieve
