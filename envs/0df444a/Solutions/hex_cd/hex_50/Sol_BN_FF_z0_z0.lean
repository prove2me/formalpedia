-- Prove2me | solution 1 for BN.FF_z0_z0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:32:00.660038+00:00
-- url     : https://prove2.me/submissions/51cc8e64-11df-4135-995b-14e47a4cdada

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_a7.hex_3b.Thm_BN_configF_z0
import Theorems.hex_f5.hex_88.Thm_BN_configF_mul_transpose_apply
import Theorems.hex_f9.hex_64.Thm_BN_e0_dot_e0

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
namespace BN
theorem _root_.solution : (configF s t ρ x * (configF s t ρ x)ᵀ) idxZ0 idxZ0 = 1 := by
  rw [configF_mul_transpose_apply, configF_z0, e0_dot_e0]
end BN
