-- Prove2me | Theorems.hex_1b.hex_2c.Thm_BN_det_submatrix_subtype_eq_orderEmb
-- name    : BN.det_submatrix_subtype_eq_orderEmb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:55:31.384319+00:00
-- url     : https://prove2.me/theorems/1b2c3c01-161b-55eb-ab83-e6cefe86dbdd
-- title:
--   BN: det submatrix subtype eq order Emb
-- statement:
--   The BN construction uses the det submatrix subtype eq order Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L896-L902
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L896-L902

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

theorem BN.det_submatrix_subtype_eq_orderEmb {n : Type*}
    [Fintype n] [LinearOrder n] [DecidableEq n]
    (A : Matrix n n ℝ) (S : Finset n) :
    (A.submatrix (Subtype.val : {x // x ∈ S} → n) Subtype.val).det =
      (A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).det := by sorry
