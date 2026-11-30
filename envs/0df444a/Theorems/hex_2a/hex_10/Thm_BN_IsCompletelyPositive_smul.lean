-- Prove2me | Theorems.hex_2a.hex_10.Thm_BN_IsCompletelyPositive_smul
-- name    : BN.IsCompletelyPositive.smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:59:20.2696+00:00
-- url     : https://prove2.me/theorems/2a109dda-c692-5824-9411-f358bd707aef
-- title:
--   Is Completely Positive: smul
-- statement:
--   The Is Completely Positive construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L37-L44
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/CP/Basic.lean#L37-L44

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

theorem BN.IsCompletelyPositive.smul {C : Matrix n n ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hC : IsCompletelyPositive C) : IsCompletelyPositive (r • C) := by sorry
