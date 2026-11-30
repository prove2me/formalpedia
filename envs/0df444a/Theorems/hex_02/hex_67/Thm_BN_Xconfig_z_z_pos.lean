-- Prove2me | Theorems.hex_02.hex_67.Thm_BN_Xconfig_z_z_pos
-- name    : BN.Xconfig_z_z_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:28.936045+00:00
-- url     : https://prove2.me/theorems/02677dd1-a9b6-408d-b97a-7872a5f12eca
-- title:
--   BN: Xconfig z z pos
-- statement:
--   The BN construction uses the Xconfig z z pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L327-L333
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L327-L333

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
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem BN.Xconfig_z_z_pos (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (i h : Fin k) :
    0 < Xconfig s t ρ x (idxZ i) (idxZ h) := by sorry
