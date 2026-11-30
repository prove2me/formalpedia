-- Prove2me | Theorems.hex_40.hex_f2.Thm_BN_det_smul_row_col
-- name    : BN.det_smul_row_col
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:50:36.325167+00:00
-- url     : https://prove2.me/theorems/40f2e9e1-6920-5e96-a42b-1fc76a00a1ce
-- title:
--   BN: det smul row col
-- statement:
--   Homogeneity: row scales `u` and column scales `v` factor out of `det`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L671-L687
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L671-L687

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
variable {k p : ℕ}
open Finset

theorem BN.det_smul_row_col {n : Type*} [Fintype n] [DecidableEq n]
    (u v : n → ℝ) (A : Matrix n n ℝ) :
    (of fun i j ↦ u i * v j * A i j).det =
      (∏ i, u i) * (∏ j, v j) * A.det := by sorry
