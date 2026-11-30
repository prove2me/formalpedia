-- Prove2me | Theorems.hex_0c.hex_7f.Thm_P2M_BN_config__eq_sum_b7d7c419412f
-- name    : P2M_BN_config__eq_sum_b7d7c419412f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:09:43.109292+00:00
-- url     : https://prove2.me/theorems/0c7fb8c2-74b4-5399-a16e-1daf87570dd7
-- title:
--   P2 M BN config  eq sum b7d7c419412f: P2 M BN config  eq sum b7d7c419412f
-- statement:
--   The P2 M BN config  eq sum b7d7c419412f construction uses the P2 M BN config  eq sum b7d7c419412f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L151-L164
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L151-L164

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

theorem P2M_BN_config__eq_sum_b7d7c419412f (s t : Fin k → ℝ) {ρ : Fin p → ℝ} (hρ : ∀ j, 0 < ρ j)
    (x : Fin p → ℝ) :
    configγ s t ρ x = ∑ i, s i * configH t ρ x i / configD t ρ x i := by sorry

alias «BN».«configγ_eq_sum» := P2M_BN_config__eq_sum_b7d7c419412f
