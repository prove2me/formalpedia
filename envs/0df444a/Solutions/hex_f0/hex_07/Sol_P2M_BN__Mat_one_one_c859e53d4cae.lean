-- Prove2me | solution 1 for P2M_BN__Mat_one_one_c859e53d4cae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:05:21.752869+00:00
-- url     : https://prove2.me/submissions/c1fdc8d9-c818-45c8-9ab5-e6da4e456f1d

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_46.hex_68.Thm_BN_Vvec_one
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_74.hex_ef.Thm_P2M_BN___11_651df7ec79ef
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (γ : ℝ) (hγ : 0 < γ) :
    𝒦Mat t q γ 1 1 = 1 + 2 * m t q 2 + 2 * m t q 1 ^ 2 / γ := by
  unfold 𝒦Mat
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, 𝒜_11, Vvec_one, smul_eq_mul]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hγ.ne']
  rw [hsq]
end BN
