-- Prove2me | Theorems.hex_14.hex_a0.Thm_BN_IsCompletelyPositive_add
-- name    : BN.IsCompletelyPositive.add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:59:17.960057+00:00
-- url     : https://prove2.me/theorems/14a01e35-ba1b-5eb0-aacf-69c49bfba286
-- title:
--   Is Completely Positive: add
-- statement:
--   The Is Completely Positive construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L47-L58
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L47-L58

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

theorem BN.IsCompletelyPositive.add {C D : Matrix n n ℝ}
    (hC : IsCompletelyPositive C) (hD : IsCompletelyPositive D) :
    IsCompletelyPositive (C + D) := by sorry
