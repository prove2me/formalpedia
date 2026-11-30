-- Prove2me | solution 1 for P2M_BN__Mat01_inv_ratio_3a34e7f3b1c0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:14:18.670806+00:00
-- url     : https://prove2.me/submissions/165cf5b5-5f80-4771-9fcd-af138279d0f8

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_97.hex_79.Thm_P2M_BN__Mat01_inv_one_one_2ccef0001dd2
import Theorems.hex_8a.hex_83.Thm_P2M_BN__Mat01_inv_one_zero_67e01d030394
import Theorems.hex_07.hex_88.Thm_BN_D2_pos
import Theorems.hex_3a.hex_4b.Thm_BN_a0_pos


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    ((𝒦Mat t q γ).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 0 /
        ((𝒦Mat t q γ).submatrix Fin.castSucc Fin.castSucc)⁻¹ 1 1 =
      Real.sqrt 2 * m t q 1 / a0 t q := by
  rw [𝒦Mat01_inv_one_zero t q γ hq hγ, 𝒦Mat01_inv_one_one t q γ hq hγ]
  have hD : D2 t q ≠ 0 := (D2_pos t q hq).ne'
  have ha : a0 t q ≠ 0 := (a0_pos t q hq).ne'
  field_simp [hD, ha]
end BN
