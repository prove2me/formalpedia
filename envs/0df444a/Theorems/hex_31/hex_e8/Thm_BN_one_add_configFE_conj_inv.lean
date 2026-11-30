-- Prove2me | Theorems.hex_31.hex_e8.Thm_BN_one_add_configFE_conj_inv
-- name    : BN.one_add_configFE_conj_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:19:25.427963+00:00
-- url     : https://prove2.me/theorems/31e85c6f-5cd3-5a54-a36e-9bdef19aea64
-- title:
--   BN: one add config FE conj inv
-- statement:
--   The BN construction uses the one add config FE conj inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1241-L1288
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1241-L1288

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

theorem BN.one_add_configFE_conj_inv (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (configFE s t ρ x)ᵀ * (configLEE s t ρ x)⁻¹ * configFE s t ρ x =
      𝒦Mat t (configQ s t ρ x) (configγ s t ρ x) := by sorry
