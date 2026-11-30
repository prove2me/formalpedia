-- Prove2me | Theorems.hex_3f.hex_b8.Thm_BN_idxZ0_eq
-- name    : BN.idxZ0_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:27:59.926441+00:00
-- url     : https://prove2.me/theorems/3fb8b3de-9190-541e-b926-6d329a23f27e
-- title:
--   BN: idx Z0 eq
-- statement:
--   The BN construction uses the idx Z0 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L53-L56
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L53-L56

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

theorem BN.idxZ0_eq : (idxZ0 : ConfigIdx k p) = 0 := by sorry
