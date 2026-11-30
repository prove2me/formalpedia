-- Prove2me | Theorems.hex_19.hex_91.Thm_BN_det_submatrix_finset_eq
-- name    : BN.det_submatrix_finset_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:54:41.190343+00:00
-- url     : https://prove2.me/theorems/1991613e-0afd-5846-99d8-03109b492276
-- title:
--   BN: det submatrix finset eq
-- statement:
--   Equal index Finsets give equal principal minors.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L350-L354
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L350-L354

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
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.det_submatrix_finset_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {s t : Finset n} (h : s = t) :
    (A.submatrix (Subtype.val : {x // x ∈ s} → n) Subtype.val).det =
      (A.submatrix (Subtype.val : {x // x ∈ t} → n) Subtype.val).det := by sorry
