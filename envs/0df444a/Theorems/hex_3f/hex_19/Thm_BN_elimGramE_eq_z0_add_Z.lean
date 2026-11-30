-- Prove2me | Theorems.hex_3f.hex_19.Thm_BN_elimGramE_eq_z0_add_Z
-- name    : BN.elimGramE_eq_z0_add_Z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:03:28.540965+00:00
-- url     : https://prove2.me/theorems/3f193937-0920-5580-bb8e-fe7f988760d0
-- title:
--   BN: elim Gram E eq z0 add Z
-- statement:
--   The BN construction uses the elim Gram E eq z0 add Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1668-L1680
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1668-L1680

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

theorem BN.elimGramE_eq_z0_add_Z (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) (α β : ConfigIdx k p) :
    elimGramE s t ρ x α β =
      (M (Xconfig s t ρ x) α idxZ0) *
          ((M (Xconfig s t ρ x) idxZ0 idxZ0)⁻¹ *
            M (Xconfig s t ρ x) β idxZ0) +
        elimGramZLead s t ρ x le_rfl α β := by sorry
