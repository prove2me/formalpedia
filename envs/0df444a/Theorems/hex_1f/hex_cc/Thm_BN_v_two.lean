-- Prove2me | Theorems.hex_1f.hex_cc.Thm_BN_v_two
-- name    : BN.v_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:06:36.663926+00:00
-- url     : https://prove2.me/theorems/1fcc6670-6970-5a29-afdd-0071fd1bd70f
-- title:
--   BN: v two
-- statement:
--   The BN construction uses the v two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L65-L65
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L65-L65

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section

theorem BN.v_two (s : ℝ) : v s 2 = s ^ 2 := by sorry
