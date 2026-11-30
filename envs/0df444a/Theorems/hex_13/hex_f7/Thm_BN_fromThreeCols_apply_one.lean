-- Prove2me | Theorems.hex_13.hex_f7.Thm_BN_fromThreeCols_apply_one
-- name    : BN.fromThreeCols_apply_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:13.930806+00:00
-- url     : https://prove2.me/theorems/13f74970-df69-4be3-9782-3aadbdd4d98b
-- title:
--   BN: from Three Cols apply one
-- statement:
--   The BN construction uses the from Three Cols apply one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L44-L45
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L44-L45

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section

theorem BN.fromThreeCols_apply_one (c0 c1 c2 : Fin 3 → ℝ) (i : Fin 3) :
    fromThreeCols c0 c1 c2 i 1 = c1 i := by sorry
