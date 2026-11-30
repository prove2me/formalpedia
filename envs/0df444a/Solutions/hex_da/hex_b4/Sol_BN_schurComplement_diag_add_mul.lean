-- Prove2me | solution 1 for BN.schurComplement_diag_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:25:26.472661+00:00
-- url     : https://prove2.me/submissions/8abb4357-3c6a-41de-b550-e23a2d9243ac

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_0c.hex_a8.Thm_BN_mul_one_sub_conj

set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution {ε τ : Type*} [Fintype ε] [DecidableEq ε]
    (Lred : Matrix τ τ R) (U : Matrix τ κ R) (FE : Matrix ε κ R)
    (A : Matrix ε ε R) :
    (Lred + U * Uᵀ) - U * FEᵀ * A⁻¹ * FE * Uᵀ =
      Lred + U * ((1 : Matrix κ κ R) - FEᵀ * A⁻¹ * FE) * Uᵀ := by
  rw [mul_one_sub_conj]
  abel
end BN
