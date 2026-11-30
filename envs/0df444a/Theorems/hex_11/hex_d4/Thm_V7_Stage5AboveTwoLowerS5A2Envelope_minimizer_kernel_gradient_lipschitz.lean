-- Prove2me | Theorems.hex_11.hex_d4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_minimizer_kernel_gradient_lipschitz
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.minimizer_kernel_gradient_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:18.064541+00:00
-- url     : https://prove2.me/theorems/11d496c0-34ee-4896-9d13-8a0204d6ccb8
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: minimizer kernel gradient lipschitz
-- statement:
--   Exact minimizer-gradient Lipschitz estimate, conditional only on the local
--   kernel cocoercivity wheel.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ConditionalSmoothness.lean#L86-L138
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ConditionalSmoothness.lean#L86-L138

import Definitions.hex_7c.hex_9c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeSupport
import Definitions.hex_1a.hex_1c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ConditionalSmoothness
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.minimizer_kernel_gradient_lipschitz
    (kernel : SmoothingKernelData p d) {chi M : ℝ}
    (hp : 1 < p) (hchi : 0 < chi) (hM : 0 ≤ M)
    (ell : Point d → ℝ) (hconv : O3.IsConvexObjective ell)
    (hgradPhi : O3.IsCoordinateGradient kernel.phi kernel.gradPhi)
    (hcoco : KernelCocoerciveOnUnit p M kernel.gradPhi)
    {x y vx vy : Point d}
    (hvx : IsInfimalMinimizer kernel chi ell x vx)
    (hvy : IsInfimalMinimizer kernel chi ell y vy)
    (hux : lpNorm p ((1 / chi) • vx) ≤ 1)
    (huy : lpNorm p ((1 / chi) • vy) ≤ 1) :
    lpNorm (conjugateExponent p)
        (kernel.gradPhi ((1 / chi) • vx) -
          kernel.gradPhi ((1 / chi) • vy)) ≤
      (M / chi) * lpNorm p (x - y) := by sorry
