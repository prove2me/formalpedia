-- Prove2me | Theorems.hex_14.hex_b2.Thm_BN_configF_y
-- name    : BN.configF_y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:15:46.230141+00:00
-- url     : https://prove2.me/theorems/14b21175-3ce6-40e4-8928-a9fd272101a6
-- title:
--   BN: config F y
-- statement:
--   The BN construction uses the config F y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L193-L195
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L193-L195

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

theorem BN.configF_y (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (j : Fin p) :
    configF s t ρ x (idxY j) = ρ j • b (x j) := by sorry
