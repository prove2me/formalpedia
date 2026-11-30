-- Prove2me | solution 1 for P2M_BN__Mat_one_zero_0a371f7dbcea
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:37:41.741908+00:00
-- url     : https://prove2.me/submissions/7254cbcd-6edd-484f-964f-6270f0ce1902

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_46.hex_68.Thm_BN_Vvec_one
import Theorems.hex_8f.hex_5a.Thm_BN_Vvec_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_16.hex_b6.Thm_P2M_BN___10_31fa46cf0d1f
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
    𝒦Mat t q γ 1 0 = -Real.sqrt 2 * m t q 1 * (γ + a0 t q) / γ := by
  unfold 𝒦Mat
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, 𝒜_10, Vvec_one, Vvec_zero,
    smul_eq_mul]
  field_simp [hγ.ne']
  ring
end BN
