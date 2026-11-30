-- Prove2me | Theorems.hex_09.hex_1b.Thm_BN_neg_one_div_le_of_nonneg
-- name    : BN.neg_one_div_le_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:09:16.677809+00:00
-- url     : https://prove2.me/theorems/091b8cd2-2a70-5e07-8563-ded8c6594a66
-- title:
--   BN: neg one div le of nonneg
-- statement:
--   EL09: a last argument `x ≥ 0` follows every `-1 / t a`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L794-L796
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L794-L796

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

theorem BN.neg_one_div_le_of_nonneg {ta x : ℝ} (hta : 0 < ta) (hx : 0 ≤ x) :
    -1 / ta ≤ x := by sorry
