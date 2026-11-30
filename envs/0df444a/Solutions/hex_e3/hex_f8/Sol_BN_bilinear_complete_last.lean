-- Prove2me | solution 1 for BN.bilinear_complete_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:49:30.829398+00:00
-- url     : https://prove2.me/submissions/64ca2158-9d3f-4cbf-9040-648de8a665d7

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Theorems.hex_8c.hex_fe.Thm_BN_mulVec_fin3
import Theorems.hex_39.hex_9f.Thm_BN_dotProduct_mulVec_fin3
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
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
theorem _root_.solution (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsHermitian)
    (z w : Fin 3 → ℝ) (h22 : M 2 2 ≠ 0) :
    z ⬝ᵥ M *ᵥ w =
      (M *ᵥ z) 2 * (M *ᵥ w) 2 / M 2 2 +
      z 0 * w 0 * (M 0 0 - M 0 2 * M 2 0 / M 2 2) +
      z 0 * w 1 * (M 0 1 - M 0 2 * M 2 1 / M 2 2) +
      z 1 * w 0 * (M 1 0 - M 1 2 * M 2 0 / M 2 2) +
      z 1 * w 1 * (M 1 1 - M 1 2 * M 2 1 / M 2 2) := by
  have hsym (i j : Fin 3) : M i j = M j i := by
    simpa using (hM.apply i j).symm
  field_simp [h22]
  simp only [mulVec_fin3, dotProduct_mulVec_fin3]
  rw [hsym 0 2, hsym 1 2, hsym 0 1]
  ring
end BN
