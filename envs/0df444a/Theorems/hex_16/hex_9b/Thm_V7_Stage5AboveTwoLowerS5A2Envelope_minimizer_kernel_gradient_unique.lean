-- Prove2me | Theorems.hex_16.hex_9b.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_minimizer_kernel_gradient_unique
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.minimizer_kernel_gradient_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:44:14.914819+00:00
-- url     : https://prove2.me/theorems/169b2d50-244e-4b4c-9566-1f96afeaac4e
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: minimizer kernel gradient unique
-- statement:
--   Any two minimizers at the same centre induce exactly the same kernel
--   gradient.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ConditionalSmoothness.lean#L142-L167
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/ConditionalSmoothness.lean#L142-L167

import Definitions.hex_7c.hex_9c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeSupport
import Definitions.hex_1a.hex_1c.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_ConditionalSmoothness
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.minimizer_kernel_gradient_unique
    (kernel : SmoothingKernelData p d) {chi M : ℝ}
    (hp : 1 < p) (hchi : 0 < chi) (hM : 0 ≤ M)
    (ell : Point d → ℝ) (hconv : O3.IsConvexObjective ell)
    (hgradPhi : O3.IsCoordinateGradient kernel.phi kernel.gradPhi)
    (hcoco : KernelCocoerciveOnUnit p M kernel.gradPhi)
    {x vx vy : Point d}
    (hvx : IsInfimalMinimizer kernel chi ell x vx)
    (hvy : IsInfimalMinimizer kernel chi ell x vy)
    (hux : lpNorm p ((1 / chi) • vx) ≤ 1)
    (huy : lpNorm p ((1 / chi) • vy) ≤ 1) :
    kernel.gradPhi ((1 / chi) • vx) =
      kernel.gradPhi ((1 / chi) • vy) := by sorry
