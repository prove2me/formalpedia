-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.lowerKernelPhi_coordinate_gradient_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:46.739296+00:00
-- url     : https://prove2.me/submissions/0ed5bda8-6bc5-4f1e-b2b9-c117d891ae82

import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
import Definitions.hex_f9.hex_d9.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientNonzero
import Theorems.hex_42.hex_2c.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasFDerivAt_lowerKernelPhi_of_ne_zero

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {r theta : ℝ}
    (hr : 1 < r) (x : Point d) (hx : x ≠ 0) :
    fderiv ℝ (lowerKernelPhi r theta) x = kernelFDeriv r theta x :=
  (hasFDerivAt_lowerKernelPhi_of_ne_zero hr x hx).fderiv
end V7.Stage5AboveTwoLower.S5ARepair
