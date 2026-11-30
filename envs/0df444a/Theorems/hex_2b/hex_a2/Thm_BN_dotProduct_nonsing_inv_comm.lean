-- Prove2me | Theorems.hex_2b.hex_a2.Thm_BN_dotProduct_nonsing_inv_comm
-- name    : BN.dotProduct_nonsing_inv_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:06:16.012133+00:00
-- url     : https://prove2.me/theorems/2ba2a97a-4e8e-5a2a-9052-7cd0906463a8
-- title:
--   BN: dot Product nonsing inv comm
-- statement:
--   The BN construction uses the dot Product nonsing inv comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1689-L1694
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1689-L1694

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

theorem BN.dotProduct_nonsing_inv_comm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (hU : IsUnit A) (x y : n → ℝ) :
    x ⬝ᵥ (A⁻¹ *ᵥ y) = y ⬝ᵥ (A⁻¹ *ᵥ x) := by sorry
