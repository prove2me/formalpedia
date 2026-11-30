-- Prove2me | Theorems.hex_07.hex_93.Thm_BN_configLEE_quad
-- name    : BN.configLEE_quad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:44:29.069128+00:00
-- url     : https://prove2.me/theorems/0793ba89-4457-5eb0-a33a-a0ce1029b8f8
-- title:
--   BN: config LEE quad
-- statement:
--   The BN construction uses the config LEE quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L780-L797
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L780-L797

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

theorem BN.configLEE_quad (v : Option (Fin k) → ℝ) :
    v ⬝ᵥ configLEE s t ρ x *ᵥ v =
      ∑ i, s i * (v none - v (some i)) ^ 2 +
        ∑ i, s i * configH t ρ x i * v (some i) ^ 2 := by sorry
