-- Prove2me | Theorems.hex_28.hex_a4.Thm_BN_det_add_diagonal_eq_sum
-- name    : BN.det_add_diagonal_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:57:02.371369+00:00
-- url     : https://prove2.me/theorems/28a46f96-b10b-5e26-a544-73d8542e05cf
-- title:
--   BN: det add diagonal eq sum
-- statement:
--   EL04: `det(A + diagonal d)` expands over kept index sets `S`.
--   The product runs over the complementary (deleted) diagonal entries, and the
--   leftover minor is the principal submatrix of `A` on `S`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L359-L395
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L359-L395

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

theorem BN.det_add_diagonal_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (d : n → ℝ) :
    (A + diagonal d).det =
      ∑ S : Finset n,
        (∏ i ∈ Sᶜ, d i) *
          (A.submatrix (Subtype.val : {x // x ∈ S} → n)
            (Subtype.val : {x // x ∈ S} → n)).det := by sorry
