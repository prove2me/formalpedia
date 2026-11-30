-- Prove2me | Theorems.hex_16.hex_50.Thm_BN_schurComplementEntry_diag_pos_of_posDef
-- name    : BN.schurComplementEntry_diag_pos_of_posDef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:44:40.013466+00:00
-- url     : https://prove2.me/theorems/1650dad5-b159-590e-a1bf-be22b32effd1
-- title:
--   BN: schur Complement Entry diag pos of pos Def
-- statement:
--   A diagonal Schur residual of a PD matrix is a ratio of positive principal
--   minors, hence positive.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L273-L282
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L273-L282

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

theorem BN.schurComplementEntry_diag_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {m : ℕ} (e : Fin m → n) (he : e.Injective)
    {α : n} (hα : α ∉ Set.range e) :
    0 < schurComplementEntry A e α α := by sorry
