-- Prove2me | Theorems.hex_11.hex_2f.Thm_BN_Xconfig_eq_mul_transpose
-- name    : BN.Xconfig_eq_mul_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:41.085305+00:00
-- url     : https://prove2.me/theorems/112faee7-10ae-5313-8eae-a7bd03d4702f
-- title:
--   BN: Xconfig eq mul transpose
-- statement:
--   The BN construction uses the Xconfig eq mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L163-L166
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L163-L166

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

theorem BN.Xconfig_eq_mul_transpose (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Xconfig s t ρ x = configMat s t ρ x * (configMat s t ρ x)ᵀ := by sorry
