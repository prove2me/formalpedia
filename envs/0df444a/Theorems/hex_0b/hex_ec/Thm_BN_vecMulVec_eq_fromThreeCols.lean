-- Prove2me | Theorems.hex_0b.hex_ec.Thm_BN_vecMulVec_eq_fromThreeCols
-- name    : BN.vecMulVec_eq_fromThreeCols
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:04.445241+00:00
-- url     : https://prove2.me/theorems/0becd839-39eb-40db-87ac-dabdf4ab8be1
-- title:
--   BN: vec Mul Vec eq from Three Cols
-- statement:
--   The BN construction uses the vec Mul Vec eq from Three Cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L103-L106
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/N.lean#L103-L106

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

theorem BN.vecMulVec_eq_fromThreeCols (u v : Fin 3 → ℝ) :
    vecMulVec u v = fromThreeCols (v 0 • u) (v 1 • u) (v 2 • u) := by sorry
