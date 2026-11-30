-- Prove2me | Theorems.hex_37.hex_31.Thm_BN_exists_split_of_le_sum
-- name    : BN.exists_split_of_le_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:28:34.372537+00:00
-- url     : https://prove2.me/theorems/3731dae5-11bd-53ca-b9e8-e891cb8ca334
-- title:
--   BN: exists split of le sum
-- statement:
--   The BN construction uses the exists split of le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2387-L2424
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2387-L2424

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
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem BN.exists_split_of_le_sum {q : ℕ} (bound : Fin q → ℝ) (h : ℝ)
    (h0 : 0 ≤ h) (hb : ∀ a, 0 ≤ bound a) (hle : h ≤ ∑ a, bound a) :
    ∃ alloc : Fin q → ℝ,
      (∀ a, 0 ≤ alloc a) ∧ (∀ a, alloc a ≤ bound a) ∧ ∑ a, alloc a = h := by sorry
