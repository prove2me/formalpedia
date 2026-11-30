-- Prove2me | Theorems.hex_2c.hex_78.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpNorm_kernelGradientVector
-- name    : V7.Stage5AboveTwoLower.S5AFinalRepair.lpNorm_kernelGradientVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:48:34.904011+00:00
-- url     : https://prove2.me/theorems/2c7843f8-a64d-4550-b639-04b774c71c5f
-- title:
--   S5 AFinal Repair: lp Norm kernel Gradient Vector
-- statement:
--   Exact dual norm of the concrete kernel gradient.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AFinalRepair/OriginFrechet.lean#L89-L120
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AFinalRepair/OriginFrechet.lean#L89-L120

import Definitions.hex_09.hex_e3.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Mathlib.Analysis.InnerProductSpace.NormPow
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
set_option autoImplicit true
open scoped BigOperators
open Asymptotics
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AFinalRepair
open S5ARepair

theorem V7.Stage5AboveTwoLower.S5AFinalRepair.lpNorm_kernelGradientVector {r theta : ℝ} (hr : 2 < r)
    (htheta : 1 < theta) {d : ℕ} (x : Point d) :
    O3.lpNorm (O3.conjugateExponent r) (kernelGradientVector r theta x) =
      4 * theta * O3.lpNorm r x ^ (2 * theta - 1) := by sorry
