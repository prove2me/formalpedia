-- Prove2me | Theorems.hex_10.hex_6e.Thm_BN_eq_of_lt_pair
-- name    : BN.eq_of_lt_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:30:09.374963+00:00
-- url     : https://prove2.me/theorems/106e3b96-42dd-5414-985c-ab1546888308
-- title:
--   BN: eq of lt pair
-- statement:
--   The BN construction uses the eq of lt pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2518-L2522
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2518-L2522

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
variable [LinearOrder n]

theorem BN.eq_of_lt_pair {a b c d : n} (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Set n) = {c, d}) : a = c ∧ b = d := by sorry
