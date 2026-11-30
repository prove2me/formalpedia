-- Prove2me | Theorems.hex_2e.hex_1f.Thm_BN_M_Xconfig_symm
-- name    : BN.M_Xconfig_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:32:12.302128+00:00
-- url     : https://prove2.me/theorems/2e1f5fd9-bdab-5e3f-a3de-dc1a2b66f98e
-- title:
--   BN: M Xconfig symm
-- statement:
--   The BN construction uses the M Xconfig symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L500-L506
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L500-L506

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

theorem BN.M_Xconfig_symm (α β : ConfigIdx k p) :
    M (Xconfig s t ρ x) α β = M (Xconfig s t ρ x) β α := by sorry
