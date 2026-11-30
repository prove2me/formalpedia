-- Prove2me | Theorems.hex_06.hex_0a.Thm_BN_isCompletelyPositive_vecMulVec
-- name    : BN.isCompletelyPositive_vecMulVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:59:19.954062+00:00
-- url     : https://prove2.me/theorems/060a13b0-d382-5730-b996-0fc482264bdd
-- title:
--   BN: is Completely Positive vec Mul Vec
-- statement:
--   The BN construction uses the is Completely Positive vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L32-L34
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L32-L34

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n]

theorem BN.isCompletelyPositive_vecMulVec {p : n → ℝ} (hp : 0 ≤ p) :
    IsCompletelyPositive (vecMulVec p p) := by sorry
