-- Prove2me | Theorems.hex_02.hex_e0.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelLine_eq_radial_of_eq_zero
-- name    : V7.Stage5AboveTwoLower.S5ARepair.kernelLine_eq_radial_of_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:47:02.310363+00:00
-- url     : https://prove2.me/theorems/02e08360-6dfa-5e6f-9348-3c367793119f
-- title:
--   S5 ARepair: kernel Line eq radial of eq zero
-- statement:
--   Along a line passing through the whole-vector origin, the kernel is an
--   exact scalar homogeneous power. This is the form used to treat the origin
--   without differentiating a negative power of the power sum there.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelLineCalculus.lean#L107-L123
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5ARepair/KernelLineCalculus.lean#L107-L123

import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Definitions.hex_63.hex_07.Def_O3_Stage2RouteA
import Definitions.hex_9d.hex_ca.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelLineCalculus
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
open O3.Stage2RouteA

theorem V7.Stage5AboveTwoLower.S5ARepair.kernelLine_eq_radial_of_eq_zero {r theta : ℝ}
    (hr : 1 ≤ r) (x h : Point d) (t : ℝ) (hz : x + t • h = 0) :
    kernelLine r theta x h = fun s : ℝ ↦
      2 * (lpNorm r h) ^ (2 * theta) * |s - t| ^ (2 * theta) := by sorry
