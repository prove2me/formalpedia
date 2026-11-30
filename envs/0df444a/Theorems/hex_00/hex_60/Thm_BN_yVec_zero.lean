-- Prove2me | Theorems.hex_00.hex_60.Thm_BN_yVec_zero
-- name    : BN.yVec_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:34.12705+00:00
-- url     : https://prove2.me/theorems/006013d2-65bc-5e66-98b2-37140fc89678
-- title:
--   BN: y Vec zero
-- statement:
--   The BN construction uses the y Vec zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L123-L124
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L123-L124

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}

theorem BN.yVec_zero (ρ x : Fin p → ℝ) (j : Fin p) :
    yVec ρ x j 0 = Real.sqrt (ρ j) * x j := by sorry

attribute [defeq] BN.yVec_zero
