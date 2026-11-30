-- Prove2me | Theorems.hex_23.hex_c1.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasDerivAt_kernelLine_radialGradient_at_zero
-- name    : V7.Stage5AboveTwoLower.S5ARepair.hasDerivAt_kernelLine_radialGradient_at_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:40:31.863963+00:00
-- url     : https://prove2.me/theorems/23c121b9-9354-4c2e-b30c-9cdd6d40bcb6
-- title:
--   S5 ARepair: has Deriv At kernel Line radial Gradient at zero
-- statement:
--   The derivative of the scalar radial model has derivative zero at the
--   origin when the homogeneous degree is strictly above two. This is the second
--   origin calculation needed for the continuous Hessian extension.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelLineCalculus.lean#L148-L164
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelLineCalculus.lean#L148-L164

import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Definitions.hex_63.hex_07.Def_O3_Stage2RouteA
import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
open O3.Stage2RouteA

theorem V7.Stage5AboveTwoLower.S5ARepair.hasDerivAt_kernelLine_radialGradient_at_zero {r theta : ℝ}
    (htheta : 1 < theta) (h : Point d) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ 4 * theta * (lpNorm r h) ^ (2 * theta) *
        O3.Experimental.scalarJ (2 * theta) (s - t)) 0 t := by sorry
