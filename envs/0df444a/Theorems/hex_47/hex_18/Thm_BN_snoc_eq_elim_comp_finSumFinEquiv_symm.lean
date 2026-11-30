-- Prove2me | Theorems.hex_47.hex_18.Thm_BN_snoc_eq_elim_comp_finSumFinEquiv_symm
-- name    : BN.snoc_eq_elim_comp_finSumFinEquiv_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:40:35.346845+00:00
-- url     : https://prove2.me/theorems/4718dc59-4b53-58f8-bfd3-b27f103df69f
-- title:
--   BN: snoc eq elim comp fin Sum Fin Equiv symm
-- statement:
--   The BN construction uses the snoc eq elim comp fin Sum Fin Equiv symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L59-L71
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L59-L71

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

theorem BN.snoc_eq_elim_comp_finSumFinEquiv_symm (e : Fin r → ι) (x : ι) :
    Fin.snoc e x =
      Sum.elim e (fun _ : Fin 1 ↦ x) ∘ (finSumFinEquiv (m := r) (n := 1)).symm := by sorry
