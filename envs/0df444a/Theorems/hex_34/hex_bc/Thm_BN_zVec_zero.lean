-- Prove2me | Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
-- name    : BN.zVec_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:29.244055+00:00
-- url     : https://prove2.me/theorems/34bc341a-a834-526b-864a-3f166af39d9b
-- title:
--   BN: z Vec zero
-- statement:
--   The BN construction uses the z Vec zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L119-L120
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L119-L120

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

theorem BN.zVec_zero (s t : Fin k → ℝ) (i : Fin k) :
    zVec s t i 0 = -Real.sqrt (s i) := by sorry

attribute [defeq] BN.zVec_zero
