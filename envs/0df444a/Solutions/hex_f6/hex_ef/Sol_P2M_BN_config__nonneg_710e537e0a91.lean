-- Prove2me | solution 1 for P2M_BN_config__nonneg_710e537e0a91
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:20:12.692404+00:00
-- url     : https://prove2.me/submissions/854c6c1f-130c-48d3-801e-de386fce0a72

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_0c.hex_7f.Thm_P2M_BN_config__eq_sum_b7d7c419412f
import Theorems.hex_85.hex_b5.Thm_BN_configD_pos
import Theorems.hex_ac.hex_de.Thm_BN_configH_nonneg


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
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) {ρ : Fin p → ℝ} (hρ : ∀ j, 0 < ρ j)
    (x : Fin p → ℝ) (hs : ∀ i, 0 < s i) :
    0 ≤ configγ s t ρ x := by
  rw [configγ_eq_sum s t hρ x]
  exact sum_nonneg fun i _ =>
    div_nonneg (mul_nonneg (hs i).le (configH_nonneg t hρ x i))
      (configD_pos t hρ x i).le
end BN
