-- Prove2me | Theorems.hex_22.hex_2b.Thm_BN_elimIDiag_eq_zero_of_not_mem
-- name    : BN.elimIDiag_eq_zero_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:47:59.673329+00:00
-- url     : https://prove2.me/theorems/222b7bc4-4e64-50be-8fa3-7c88eb752535
-- title:
--   BN: elim IDiag eq zero of not mem
-- statement:
--   The BN construction uses the elim IDiag eq zero of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L462-L466
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L462-L466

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

theorem BN.elimIDiag_eq_zero_of_not_mem (s d : Fin k → ℝ) {m : ℕ} (e : Fin m → Fin k)
    {a : Fin m.succ} (ha : a ∉ elimI m) : elimIDiag s d e a = 0 := by sorry
