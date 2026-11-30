-- Prove2me | Theorems.hex_24.hex_02.Thm_BN_fromThreeCols_add
-- name    : BN.fromThreeCols_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:28:03.149004+00:00
-- url     : https://prove2.me/theorems/24024a1e-acf7-5103-b879-e767edc81602
-- title:
--   BN: from Three Cols add
-- statement:
--   The BN construction uses the from Three Cols add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L50-L54
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L50-L54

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

theorem BN.fromThreeCols_add (u0 u1 u2 v0 v1 v2 : Fin 3 → ℝ) :
    fromThreeCols (u0 + v0) (u1 + v1) (u2 + v2) =
      fromThreeCols u0 u1 u2 + fromThreeCols v0 v1 v2 := by sorry
