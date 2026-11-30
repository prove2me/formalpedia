-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.continuousAt_kernelHessian_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:47:34.400424+00:00
-- url     : https://prove2.me/submissions/b929aa0d-a723-40cc-bc72-859edec80c8d

import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Theorems.hex_9b.hex_60.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_continuousAt_kernelHessianCoord_of_ne_zero

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) {d : ℕ} (x : Point d) (hx : x ≠ 0) :
    ContinuousAt (kernelHessian (d := d) r theta) x := by
  have hcoords : ContinuousAt
      (fun y : Point d ↦ fun i ↦ kernelHessianCoord r theta y i) x :=
    continuousAt_pi.mpr fun i ↦ continuousAt_kernelHessianCoord_of_ne_zero hr x hx i
  have h := (assemblePiCLM (d := d)).continuous.continuousAt.comp' hcoords
  change ContinuousAt
    (fun y : Point d ↦ ContinuousLinearMap.pi
      (fun i ↦ kernelHessianCoord r theta y i)) x
  exact h
end V7.Stage5AboveTwoLower.S5AGlobalC2
