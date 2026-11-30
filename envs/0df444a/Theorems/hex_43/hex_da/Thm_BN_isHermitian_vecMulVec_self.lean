-- Prove2me | Theorems.hex_43.hex_da.Thm_BN_isHermitian_vecMulVec_self
-- name    : BN.isHermitian_vecMulVec_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:16:23.127227+00:00
-- url     : https://prove2.me/theorems/43da46b2-29bd-53c3-92c6-a11cccaf6a5a
-- title:
--   BN: is Hermitian vec Mul Vec self
-- statement:
--   The outer product `v vᵀ` is Hermitian.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L41-L44
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L41-L44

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

theorem BN.isHermitian_vecMulVec_self (w : Fin 3 → ℝ) :
    (vecMulVec w w).IsHermitian := by sorry
