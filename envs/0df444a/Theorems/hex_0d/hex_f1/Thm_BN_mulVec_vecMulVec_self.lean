-- Prove2me | Theorems.hex_0d.hex_f1.Thm_BN_mulVec_vecMulVec_self
-- name    : BN.mulVec_vecMulVec_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:31:21.19205+00:00
-- url     : https://prove2.me/theorems/0df16eba-ad99-59cf-a600-ce38f67ef604
-- title:
--   BN: mul Vec vec Mul Vec self
-- statement:
--   `(v vᵀ) x = (v ⬝ x) v`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L47-L49
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L47-L49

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

theorem BN.mulVec_vecMulVec_self (w x : Fin 3 → ℝ) :
    vecMulVec w w *ᵥ x = (w ⬝ᵥ x) • w := by sorry
