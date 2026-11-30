-- Prove2me | Theorems.hex_19.hex_4c.Thm_BN_zVec_one
-- name    : BN.zVec_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:23.874397+00:00
-- url     : https://prove2.me/theorems/194c7202-1855-5d01-a30a-5c74cc30b0d6
-- title:
--   BN: z Vec one
-- statement:
--   The BN construction uses the z Vec one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L121-L122
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L121-L122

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

theorem BN.zVec_one (s t : Fin k → ℝ) (i : Fin k) :
    zVec s t i 1 = Real.sqrt (s i) * t i := by sorry
