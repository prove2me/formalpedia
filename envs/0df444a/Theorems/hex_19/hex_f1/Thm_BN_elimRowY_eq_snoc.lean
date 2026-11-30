-- Prove2me | Theorems.hex_19.hex_f1.Thm_BN_elimRowY_eq_snoc
-- name    : BN.elimRowY_eq_snoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:18:57.28224+00:00
-- url     : https://prove2.me/theorems/19f1ea28-a63a-5f9b-b63e-ad92f0301226
-- title:
--   BN: elim Row Y eq snoc
-- statement:
--   The BN construction uses the elim Row Y eq snoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1065-L1073
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1065-L1073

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

theorem BN.elimRowY_eq_snoc {m : ℕ} (e : Fin m → Fin k) (ℓ : Fin p) :
    elimRowY e ℓ = Fin.snoc (idxZ (p := p) ∘ e) (idxY ℓ) := by sorry
