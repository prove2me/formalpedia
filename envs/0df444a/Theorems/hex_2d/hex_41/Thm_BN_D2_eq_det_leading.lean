-- Prove2me | Theorems.hex_2d.hex_41.Thm_BN_D2_eq_det_leading
-- name    : BN.D2_eq_det_leading
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:54:19.59915+00:00
-- url     : https://prove2.me/theorems/2d41308f-0977-54dc-94c5-5ff55677aa78
-- title:
--   BN: D2 eq det leading
-- statement:
--   `D₂` is the leading `2×2` principal minor of `𝒜`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L158-L171
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L158-L171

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
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem BN.D2_eq_det_leading :
    D2 t q = ((𝒜 t q).submatrix Fin.castSucc Fin.castSucc).det := by sorry
