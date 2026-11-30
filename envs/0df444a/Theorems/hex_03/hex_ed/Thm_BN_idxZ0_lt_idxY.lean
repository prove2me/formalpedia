-- Prove2me | Theorems.hex_03.hex_ed.Thm_BN_idxZ0_lt_idxY
-- name    : BN.idxZ0_lt_idxY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:59.46317+00:00
-- url     : https://prove2.me/theorems/03ede1cb-fe16-417b-a225-02b6d3ef22bc
-- title:
--   BN: idx Z0 lt idx Y
-- statement:
--   The BN construction uses the idx Z0 lt idx Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L68-L70
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L68-L70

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

theorem BN.idxZ0_lt_idxY (j : Fin p) : (idxZ0 : ConfigIdx k p) < idxY j := by sorry
