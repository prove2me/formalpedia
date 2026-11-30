-- Prove2me | solution 1 for BN.kernelCoeffN_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:30:19.436136+00:00
-- url     : https://prove2.me/submissions/c7701b06-e05d-4685-bce7-d74c473b2c31

import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Theorems.hex_07.hex_88.Thm_BN_D2_pos
import Theorems.hex_f8.hex_9a.Thm_P2M_BN___pos_f07458b89e97


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) : 0 ≤ kernelCoeffN t q :=
  one_div_nonneg.mpr (mul_pos (Δ_pos t q hq) (D2_pos t q hq)).le
end BN
