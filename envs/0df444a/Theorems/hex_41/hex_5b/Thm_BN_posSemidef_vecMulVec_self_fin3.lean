-- Prove2me | Theorems.hex_41.hex_5b.Thm_BN_posSemidef_vecMulVec_self_fin3
-- name    : BN.posSemidef_vecMulVec_self_fin3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:22:52.952766+00:00
-- url     : https://prove2.me/theorems/415b0043-7ee3-54ed-86eb-e58e64c37509
-- title:
--   BN: pos Semidef vec Mul Vec self fin3
-- statement:
--   The outer product `v vᵀ` is positive semidefinite.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L57-L61
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L57-L61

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

theorem BN.posSemidef_vecMulVec_self_fin3 (w : Fin 3 → ℝ) :
    (vecMulVec w w).PosSemidef := by sorry
