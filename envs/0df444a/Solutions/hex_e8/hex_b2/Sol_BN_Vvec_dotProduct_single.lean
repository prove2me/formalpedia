-- Prove2me | solution 1 for BN.Vvec_dotProduct_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:38:39.470507+00:00
-- url     : https://prove2.me/submissions/0dbbca4d-1b74-403e-a744-8f80f5b80a6c

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Theorems.hex_8f.hex_5a.Thm_BN_Vvec_zero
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
theorem _root_.solution : Vvec t q ⬝ᵥ Pi.single 0 1 = a0 t q := by
  simp [dotProduct_single, Vvec_zero]
end BN
