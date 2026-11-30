-- Prove2me | Theorems.hex_3d.hex_1c.Thm_BN_inv_fin_one_apply
-- name    : BN.inv_fin_one_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:47:40.15355+00:00
-- url     : https://prove2.me/theorems/3d1cd4a8-5196-5f24-a73c-ec59c781e01b
-- title:
--   BN: inv fin one apply
-- statement:
--   The inverse entry of a nonzero `1 × 1` matrix is the reciprocal.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L151-L160
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L151-L160

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.inv_fin_one_apply (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : A 0 0 ≠ 0) :
    A⁻¹ 0 0 = (A 0 0)⁻¹ := by sorry
