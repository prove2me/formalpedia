-- Prove2me | Theorems.hex_02.hex_dd.Thm_BN_Xconfig_z0_z0
-- name    : BN.Xconfig_z0_z0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:46:34.416069+00:00
-- url     : https://prove2.me/theorems/02dd0945-e9da-509c-9499-bdb6b1460b82
-- title:
--   BN: Xconfig z0 z0
-- statement:
--   The BN construction uses the Xconfig z0 z0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L207-L209
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L207-L209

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

theorem BN.Xconfig_z0_z0 (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Xconfig s t ρ x idxZ0 idxZ0 = 1 := by sorry
