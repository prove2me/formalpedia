-- Prove2me | Theorems.hex_2c.hex_5d.Thm_BN_elimZLead_castSucc
-- name    : BN.elimZLead_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:09:32.781242+00:00
-- url     : https://prove2.me/theorems/2c5d2c8b-cb92-5d2b-af6c-d6634b43e925
-- title:
--   BN: elim ZLead cast Succ
-- statement:
--   The BN construction uses the elim ZLead cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1824-L1829
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1824-L1829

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

theorem BN.elimZLead_castSucc (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    {m : ℕ} (hm : m + 1 ≤ k) :
    (elimZLead s t ρ x hm).submatrix Fin.castSucc Fin.castSucc =
      elimZLead s t ρ x (Nat.le_of_succ_le hm) := by sorry
