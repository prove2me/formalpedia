-- Prove2me | Theorems.hex_03.hex_c5.Thm_BN_idxY_lt_idxY_iff
-- name    : BN.idxY_lt_idxY_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:26:19.055058+00:00
-- url     : https://prove2.me/theorems/03c5a2a5-e54a-579e-b8d5-6e6fa2ac86ff
-- title:
--   BN: idx Y lt idx Y iff
-- statement:
--   The BN construction uses the idx Y lt idx Y iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2157-L2160
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2157-L2160

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem BN.idxY_lt_idxY_iff {j ℓ : Fin p} :
    (idxY (k := k) j : ConfigIdx k p) < idxY ℓ ↔ j < ℓ := by sorry
