-- Prove2me | Theorems.hex_1f.hex_54.Thm_BN_z0_one
-- name    : BN.z0_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:28.808834+00:00
-- url     : https://prove2.me/theorems/1f541b80-0ea4-5e8d-b263-a21bc122d07f
-- title:
--   BN: z0 one
-- statement:
--   The BN construction uses the z0 one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L118-L118
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L118-L118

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

theorem BN.z0_one : z0 1 = 0 := by sorry
